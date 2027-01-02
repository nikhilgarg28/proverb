// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "leveldb/cache.h"

#include <cassert>
#include <cstdlib>
#include <vector>

#include "leveldb_prvb.h"
#include "port/port.h"
#include "port/thread_annotations.h"
#include "util/cache_entry_c.h"
#include "util/hash.h"
#include "util/mutexlock.h"

namespace leveldb {

Cache::~Cache() {}

namespace {

// The cache's table and lists are written in Proverb, in cache.prvb. This file
// keeps the key, value, deleter, and public handle in C++. The shard lock
// covers both the C++ payload table and the Proverb slot table.

struct LRUHandle {
  void* value;
  void (*deleter)(const Slice&, void* value);
  LRUHandle* retired_next;
  size_t slot;    // Where the entry is in the Proverb cache
  uint32_t hash;  // Hash of key(); used for sharding
  size_t key_length;
  char key_data[1];  // Beginning of key

  Slice key() const { return Slice(key_data, key_length); }
};

}  // namespace
}  // namespace leveldb

// C++ finds each handle by its returned slot. It owns the handle and payload
// for their entire lifetime.
struct cache_entries {
  std::vector<leveldb::LRUHandle*> handles;
  leveldb::LRUHandle* retired_head = nullptr;
  leveldb::LRUHandle* retired_tail = nullptr;

  leveldb::LRUHandle* At(size_t slot) const {
    if (slot >= handles.size() || handles[slot] == nullptr) std::abort();
    return handles[slot];
  }

  void Install(size_t slot, leveldb::LRUHandle* handle) {
    if (slot >= handles.size()) {
      handles.resize(slot + 1, nullptr);
    }
    if (handles[slot] != nullptr) std::abort();
    handles[slot] = handle;
  }

  // The import can detach a payload without allocating or calling its deleter.
  void Retire(size_t slot) {
    auto* handle = At(slot);
    handles[slot] = nullptr;
    handle->retired_next = nullptr;
    if (retired_tail == nullptr) {
      retired_head = handle;
    } else {
      retired_tail->retired_next = handle;
    }
    retired_tail = handle;
  }

  // Called after Proverb returns, with the shard locked or exclusively owned.
  void DrainRetired() {
    while (retired_head != nullptr) {
      auto* handle = retired_head;
      retired_head = handle->retired_next;
      if (retired_head == nullptr) retired_tail = nullptr;
      (*handle->deleter)(handle->key(), handle->value);
      free(handle);
    }
  }
};

bool cache_entry_matches(const cache_entries* entries, size_t slot,
                         const uint8_t* key, size_t key_len) {
  return entries->At(slot)->key() ==
         leveldb::Slice(reinterpret_cast<const char*>(key), key_len);
}

void cache_entry_retire(cache_entries* entries, size_t slot) {
  entries->Retire(slot);
}

namespace leveldb {
namespace {

// A single shard of sharded cache.
class LRUCache {
 public:
  LRUCache() : rep_(lru_new(0)) {}
  ~LRUCache() {
    lru_free(rep_, &entries_);
    entries_.DrainRetired();
  }

  // Separate from constructor so caller can easily make an array of LRUCache
  void SetInitialCapacity(size_t capacity) {
    lru_set_capacity(rep_, &entries_, capacity);
    entries_.DrainRetired();
  }

  // Like Cache methods, but with an extra "hash" parameter.
  Cache::Handle* Insert(const Slice& key, uint32_t hash, void* value,
                        size_t charge,
                        void (*deleter)(const Slice& key, void* value));
  Cache::Handle* Lookup(const Slice& key, uint32_t hash);
  void Release(Cache::Handle* handle);
  void Erase(const Slice& key, uint32_t hash);
  void Prune() {
    MutexLock l(&mutex_);
    lru_prune(rep_, &entries_);
    entries_.DrainRetired();
  }
  void SetCapacity(size_t capacity) {
    MutexLock l(&mutex_);
    lru_set_capacity(rep_, &entries_, capacity);
    entries_.DrainRetired();
  }
  size_t TotalCharge() const {
    MutexLock l(&mutex_);
    return lru_total_charge(rep_);
  }

 private:
  static const uint8_t* Bytes(const Slice& s) {
    return reinterpret_cast<const uint8_t*>(s.data());
  }

  // mutex_ protects the payload table and what rep_ points to.
  mutable port::Mutex mutex_;
  ::LruCache* const rep_ GUARDED_BY(mutex_);
  cache_entries entries_ GUARDED_BY(mutex_);
};

Cache::Handle* LRUCache::Lookup(const Slice& key, uint32_t hash) {
  MutexLock l(&mutex_);
  const size_t slot = lru_lookup(rep_, &entries_, Bytes(key), key.size(), hash);
  return slot == 0 ? nullptr
                   : reinterpret_cast<Cache::Handle*>(entries_.At(slot));
}

void LRUCache::Release(Cache::Handle* handle) {
  MutexLock l(&mutex_);
  lru_release(rep_, &entries_, reinterpret_cast<LRUHandle*>(handle)->slot);
  entries_.DrainRetired();
}

Cache::Handle* LRUCache::Insert(const Slice& key, uint32_t hash, void* value,
                                size_t charge,
                                void (*deleter)(const Slice& key,
                                                void* value)) {
  MutexLock l(&mutex_);

  LRUHandle* e =
      reinterpret_cast<LRUHandle*>(malloc(sizeof(LRUHandle) - 1 + key.size()));
  e->value = value;
  e->deleter = deleter;
  e->hash = hash;
  e->key_length = key.size();
  std::memcpy(e->key_data, key.data(), key.size());

  const size_t slot =
      lru_insert(rep_, &entries_, Bytes(key), key.size(), hash, charge);
  e->slot = slot;
  entries_.Install(slot, e);
  entries_.DrainRetired();
  return reinterpret_cast<Cache::Handle*>(e);
}

void LRUCache::Erase(const Slice& key, uint32_t hash) {
  MutexLock l(&mutex_);
  lru_erase(rep_, &entries_, Bytes(key), key.size(), hash);
  entries_.DrainRetired();
}

static const int kNumShardBits = 4;
static const int kNumShards = 1 << kNumShardBits;

class ShardedLRUCache : public Cache {
 private:
  LRUCache shard_[kNumShards];
  port::Mutex id_mutex_;
  uint64_t last_id_;

  static inline uint32_t HashSlice(const Slice& s) {
    return Hash(s.data(), s.size(), 0);
  }

  static uint32_t Shard(uint32_t hash) { return hash >> (32 - kNumShardBits); }

 public:
  explicit ShardedLRUCache(size_t capacity) : last_id_(0) {
    const size_t per_shard = (capacity + (kNumShards - 1)) / kNumShards;
    for (int s = 0; s < kNumShards; s++) {
      shard_[s].SetInitialCapacity(per_shard);
    }
  }
  ~ShardedLRUCache() override {}
  Handle* Insert(const Slice& key, void* value, size_t charge,
                 void (*deleter)(const Slice& key, void* value)) override {
    const uint32_t hash = HashSlice(key);
    return shard_[Shard(hash)].Insert(key, hash, value, charge, deleter);
  }
  Handle* Lookup(const Slice& key) override {
    const uint32_t hash = HashSlice(key);
    return shard_[Shard(hash)].Lookup(key, hash);
  }
  void Release(Handle* handle) override {
    LRUHandle* h = reinterpret_cast<LRUHandle*>(handle);
    shard_[Shard(h->hash)].Release(handle);
  }
  void Erase(const Slice& key) override {
    const uint32_t hash = HashSlice(key);
    shard_[Shard(hash)].Erase(key, hash);
  }
  void* Value(Handle* handle) override {
    return reinterpret_cast<LRUHandle*>(handle)->value;
  }
  uint64_t NewId() override {
    MutexLock l(&id_mutex_);
    return ++(last_id_);
  }
  void Prune() override {
    for (int s = 0; s < kNumShards; s++) {
      shard_[s].Prune();
    }
  }
  void SetCapacity(size_t capacity) override {
    const size_t per_shard = (capacity + (kNumShards - 1)) / kNumShards;
    for (int s = 0; s < kNumShards; s++) {
      shard_[s].SetCapacity(per_shard);
    }
  }
  size_t TotalCharge() const override {
    size_t total = 0;
    for (int s = 0; s < kNumShards; s++) {
      total += shard_[s].TotalCharge();
    }
    return total;
  }
};

}  // end anonymous namespace

Cache* NewLRUCache(size_t capacity) { return new ShardedLRUCache(capacity); }

}  // namespace leveldb

// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "leveldb/cache.h"

#include <cassert>
#include <cstdio>
#include <cstdlib>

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
// keeps what C++ needs: an entry's key, value and deleter, and the mutex of each
// shard, held around every call into Proverb.

struct LRUHandle {
  void* value;
  void (*deleter)(const Slice&, void* value);
  size_t slot;    // Where the entry is in the Proverb cache
  uint32_t hash;  // Hash of key(); used for sharding
  size_t key_length;
  char key_data[1];  // Beginning of key

  Slice key() const { return Slice(key_data, key_length); }
};

LRUHandle* AsCpp(cache_entry* e) { return reinterpret_cast<LRUHandle*>(e); }
const LRUHandle* AsCpp(const cache_entry* e) {
  return reinterpret_cast<const LRUHandle*>(e);
}

}  // namespace
}  // namespace leveldb

struct cache_lookup {
  const cache_entry* found;
};

bool cache_entry_matches(const cache_entry* e, const uint8_t* key,
                         size_t key_len) {
  return leveldb::AsCpp(e)->key() ==
         leveldb::Slice(reinterpret_cast<const char*>(key), key_len);
}

bool cache_entry_same_key(const cache_entry* a, const cache_entry* b) {
  return leveldb::AsCpp(a)->key() == leveldb::AsCpp(b)->key();
}

void cache_entry_set_slot(cache_entry* e, size_t slot) {
  leveldb::AsCpp(e)->slot = slot;
}

void cache_entry_delete(cache_entry* e) {
  leveldb::LRUHandle* h = leveldb::AsCpp(e);
  (*h->deleter)(h->key(), h->value);
  free(h);
}

void cache_lookup_found(cache_lookup* out, const cache_entry* e) {
  out->found = e;
}

namespace leveldb {
namespace {

// A single shard of sharded cache.
class LRUCache {
 public:
  LRUCache() : rep_(lru_new(0)) {}
  ~LRUCache() { lru_free(rep_); }

  // Separate from constructor so caller can easily make an array of LRUCache
  void SetInitialCapacity(size_t capacity) {
    lru_set_capacity(rep_, capacity);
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
    lru_prune(rep_);
  }
  void SetCapacity(size_t capacity) {
    MutexLock l(&mutex_);
    lru_set_capacity(rep_, capacity);
  }
  size_t TotalCharge() const {
    MutexLock l(&mutex_);
    return lru_total_charge(rep_);
  }

 private:
  static const uint8_t* Bytes(const Slice& s) {
    return reinterpret_cast<const uint8_t*>(s.data());
  }

  // mutex_ protects what rep_ points to.
  mutable port::Mutex mutex_;
  ::LruCache* const rep_ GUARDED_BY(mutex_);
};

Cache::Handle* LRUCache::Lookup(const Slice& key, uint32_t hash) {
  MutexLock l(&mutex_);
  cache_lookup out = {nullptr};
  lru_lookup(rep_, Bytes(key), key.size(), hash, &out);
  return reinterpret_cast<Cache::Handle*>(const_cast<cache_entry*>(out.found));
}

void LRUCache::Release(Cache::Handle* handle) {
  MutexLock l(&mutex_);
  lru_release(rep_, reinterpret_cast<LRUHandle*>(handle)->slot);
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

  lru_insert(rep_, reinterpret_cast<cache_entry*>(e), hash, charge);
  return reinterpret_cast<Cache::Handle*>(e);
}

void LRUCache::Erase(const Slice& key, uint32_t hash) {
  MutexLock l(&mutex_);
  lru_erase(rep_, Bytes(key), key.size(), hash);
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

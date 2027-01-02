#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <vector>
#include "leveldb/cache.h"
using namespace leveldb;
static unsigned long long deleted_sum = 0, deleted_n = 0, mix = 0;
static void del(const Slice& k, void* v) {
  deleted_n++;
  for (size_t i = 0; i < k.size(); i++) mix = mix * 1099511628211ULL + (unsigned char)k[i];
  mix = mix * 1099511628211ULL + reinterpret_cast<uintptr_t>(v);
}
static unsigned long long s = 88172645463325252ULL;
static unsigned rnd(unsigned n) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s % n; }

static std::vector<void*> released_values;

static void RecordRelease(const Slice&, void* value) {
  released_values.push_back(value);
}

static void CheckHandles() {
  int original = 1;
  int replacement = 2;
  std::unique_ptr<Cache> cache(NewLRUCache(64));
  auto* inserted = cache->Insert("key", &original, 1, RecordRelease);
  auto* looked_up = cache->Lookup("key");
  auto* replaced = cache->Insert("key", &replacement, 1, RecordRelease);
  cache->Erase("key");
  if (looked_up == nullptr || cache->Lookup("key") != nullptr ||
      cache->Value(inserted) != &original ||
      cache->Value(looked_up) != &original ||
      cache->Value(replaced) != &replacement || !released_values.empty()) {
    std::abort();
  }
  cache->Release(inserted);
  if (!released_values.empty()) std::abort();
  cache->Release(looked_up);
  cache->Release(replaced);
  if (released_values != std::vector<void*>{&original, &replacement}) {
    std::abort();
  }
}

int main(int argc, char** argv) {
  bool bench = argc > 1;
  if (!bench) {
    CheckHandles();
    for (int round = 0; round < 3000; round++) {
      size_t cap = rnd(3) == 0 ? rnd(20) : rnd(2000);
      Cache* c = NewLRUCache(cap);
      std::vector<Cache::Handle*> held;
      int keys = 1 + rnd(600);
      for (int op = 0; op < 500; op++) {
        std::string k = "k" + std::to_string(rnd(keys));
        switch (rnd(10)) {
          case 0: case 1: case 2: {
            Cache::Handle* h = c->Insert(k, reinterpret_cast<void*>((uintptr_t)op), 1 + rnd(30), del);
            if (rnd(4) == 0) held.push_back(h); else c->Release(h);
            break;
          }
          case 3: case 4: case 5: {
            Cache::Handle* h = c->Lookup(k);
            mix = mix * 31 + (h ? reinterpret_cast<uintptr_t>(c->Value(h)) + 1 : 0);
            if (h) { if (rnd(3) == 0) held.push_back(h); else c->Release(h); }
            break;
          }
          case 6: case 7:
            if (!held.empty()) { size_t i = rnd(held.size()); c->Release(held[i]); held[i] = held.back(); held.pop_back(); }
            break;
          case 8: c->Erase(k); break;
          default:
            if (rnd(40) == 0) c->Prune(); else if (rnd(40) == 0) c->SetCapacity(rnd(1500));
        }
        mix = mix * 31 + c->TotalCharge();
      }
      for (auto h : held) c->Release(h);
      delete c;
      if (round % 500 == 499) printf("round %d deleted %llu mix %llu\n", round, deleted_n, mix);
    }
    return 0;
  }
  const int N = 2000000, K = 20000;
  Cache* c = NewLRUCache(16000);
  std::vector<std::string> keys;
  for (int i = 0; i < K; i++) keys.push_back("0123456789abcdef" + std::to_string(i));
  for (int i = 0; i < K; i++) c->Release(c->Insert(keys[i], nullptr, 1, del));
  auto t0 = std::chrono::steady_clock::now();
  for (int i = 0; i < N; i++) { Cache::Handle* h = c->Lookup(keys[rnd(K)]); if (h) c->Release(h); }
  auto t1 = std::chrono::steady_clock::now();
  for (int i = 0; i < N; i++) c->Release(c->Insert(keys[rnd(K)], nullptr, 1, del));
  auto t2 = std::chrono::steady_clock::now();
  auto ns = [&](auto a, auto b) { return std::chrono::duration<double, std::nano>(b - a).count() / N; };
  printf("lookup+release %.1f ns, insert+release %.1f ns\n", ns(t0, t1), ns(t1, t2));
  delete c;
}

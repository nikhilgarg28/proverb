// Several threads use one cache at once. Build against LevelDB's library:
//   g++ -O3 -std=c++17 -I<src>/include cache_threads.cc libleveldb.a -pthread
#include <atomic>
#include <chrono>
#include <cstdio>
#include <string>
#include <thread>
#include <vector>
#include "leveldb/cache.h"
using namespace leveldb;
static std::atomic<long> live{0};
static void del(const Slice&, void*) { live--; }
int main() {
  for (int t : {1, 2, 4, 8}) {
    Cache* c = NewLRUCache(16000);
    const int K = 20000, N = 1000000;
    std::vector<std::string> keys;
    for (int i = 0; i < K; i++) keys.push_back("0123456789abcdef" + std::to_string(i));
    for (int i = 0; i < K; i++) { live++; c->Release(c->Insert(keys[i], nullptr, 1, del)); }
    auto work = [&](unsigned s) {
      for (int i = 0; i < N; i++) {
        s ^= s << 13; s ^= s >> 17; s ^= s << 5;
        const std::string& k = keys[s % K];
        Cache::Handle* h = c->Lookup(k);
        if (!h) { live++; h = c->Insert(k, nullptr, 1, del); }
        c->Release(h);
        if (s % 997 == 0) c->Erase(keys[(s >> 8) % K]);
      }
    };
    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> ts;
    for (int i = 0; i < t; i++) ts.emplace_back(work, 12345u + i * 7919u);
    for (auto& x : ts) x.join();
    auto t1 = std::chrono::steady_clock::now();
    size_t charge = c->TotalCharge();
    delete c;
    printf("threads %d: %.0f ns per op, charge %zu, left undeleted %ld\n", t,
           std::chrono::duration<double, std::nano>(t1 - t0).count() / N, charge, live.load());
    live = 0;
  }
}

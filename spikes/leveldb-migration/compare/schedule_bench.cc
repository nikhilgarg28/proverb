// Times Env::Schedule. Build against LevelDB's library:
//   g++ -O3 -std=c++17 -I<src>/include schedule_bench.cc libleveldb.a -pthread
#include <atomic>
#include <chrono>
#include <cstdio>
#include <thread>
#include <vector>
#include "leveldb/env.h"
using namespace leveldb;
static std::atomic<long> done{0};
static void job(void*) { done.fetch_add(1, std::memory_order_release); }
int main() {
  Env* env = Env::Default();
  for (int t : {1, 4}) {
    const long N = 1000000;
    done = 0;
    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::thread> ts;
    for (int i = 0; i < t; i++) ts.emplace_back([&] { for (long j = 0; j < N / t; j++) env->Schedule(job, nullptr); });
    for (auto& x : ts) x.join();
    while (done.load() < N) std::this_thread::yield();
    auto t1 = std::chrono::steady_clock::now();
    printf("%d pushing: %.0f ns per job;  ", t, std::chrono::duration<double, std::nano>(t1 - t0).count() / N);
  }
  // one job at a time, so the background thread sleeps between them
  done = 0;
  auto t0 = std::chrono::steady_clock::now();
  for (long j = 1; j <= 100000; j++) { env->Schedule(job, nullptr); while (done.load() < j) {} }
  auto t1 = std::chrono::steady_clock::now();
  printf("wake and run: %.0f ns\n", std::chrono::duration<double, std::nano>(t1 - t0).count() / 100000);
}

// Gives both sides the same inputs and stops at the first difference.
//   main compare [rounds]    random, valid and damaged inputs
//   main time                how long each side takes

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>

#include "side.h"

static std::mt19937_64 rng(1);
static uint64_t Below(uint64_t n) { return rng() % n; }

// Bytes from a small set make shared prefixes, long varints and runs of 0xff
// common; plain random bytes would hardly ever make them.
static std::string Bytes(size_t n) {
  static const uint8_t some[] = {0, 1, 3, 48, 57, 65, 127, 128, 129, 254, 255};
  const bool any = Below(2);
  std::string s(n, 0);
  for (char& c : s) c = any ? rng() : some[Below(sizeof(some))];
  return s;
}

static void Same(const char* what, const std::string& a, const std::string& b) {
  if (a == b) return;
  std::printf("%s: the two sides differ\n  before: %s\n  after:  %s\n", what,
              a.c_str(), b.c_str());
  std::exit(1);
}

template <typename F, typename G>
static void Both(const char* what, F before, G after) {
  std::string a, b;
  before(&a);
  after(&b);
  Same(what, a, b);
}
#define BOTH(f, ...)                                                    \
  Both(#f, [&](std::string* out) { before::f(__VA_ARGS__, out); },      \
       [&](std::string* out) { after::f(__VA_ARGS__, out); })

static std::vector<std::string> SortedKeys(size_t n) {
  std::vector<std::string> keys;
  for (size_t i = 0; i < n; i++) keys.push_back(Bytes(1 + Below(20)));
  std::sort(keys.begin(), keys.end());
  keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
  return keys;
}

static void Compare(uint64_t rounds) {
  for (uint64_t i = 0; i < rounds; i++) {
    const std::string a = Bytes(Below(60)), b = Bytes(Below(60));
    BOTH(Numbers, a);
    const std::string digits =
        std::to_string(rng() >> Below(64)) + std::to_string(Below(99));
    BOTH(Numbers, digits);
    BOTH(Keys, a, b);
    const std::string close = a.substr(0, a.size() / 2) + b;
    BOTH(Keys, a, close);
    const uint64_t n = rng() >> Below(64);
    BOTH(Filters, a, b, n);
    BOTH(Handles, a);
    std::string footer = a + std::string(60, 0);
    footer.replace(40, 8, "\x57\xfb\x80\x8b\x24\x75\x47\xdb");
    BOTH(Handles, footer);

    const std::vector<std::string> keys = SortedKeys(Below(30));
    const int interval = 1 + Below(6);
    std::string block = before::MakeBlock(keys, interval);
    Same("MakeBlock", block, after::MakeBlock(keys, interval));
    std::vector<uint64_t> starts;
    uint64_t at = 0;
    for (uint64_t k = Below(5); k > 0; k--) starts.push_back(at += Below(9000));
    Same("MakeFilters", before::MakeFilters(keys, starts),
         after::MakeFilters(keys, starts));
    std::vector<std::string> records = keys;
    if (Below(4) == 0) records.push_back(Bytes(Below(90000)));
    // A log that is not empty at first and may run out of room.
    const uint64_t before = Below(2) * (32768 - Below(20));
    const uint64_t room = Below(4) ? 1 << 20 : before + Below(2000);
    std::string log = before::MakeLog(records, before, room);
    Same("MakeLog", log, after::MakeLog(records, before, room));
    BOTH(ReadLog, log, before);
    if (!log.empty()) log[Below(log.size())] = Bytes(1)[0];
    const uint64_t from = Below(3) ? before : Below(log.size() + 1);
    BOTH(ReadLog, log, from);

    std::string batch = std::string(12, 0);
    for (const std::string& k : keys) {
      const bool put = Below(3);
      batch.push_back(put);
      batch.push_back(k.size());
      batch += k;
      if (put) batch += std::string(1, a.size()) + a;
      batch[8]++;
    }
    BOTH(Batch, batch);
    if (Below(2)) batch[Below(batch.size())] = Bytes(1)[0];
    if (Below(2)) batch.resize(12 + Below(batch.size() - 11));
    BOTH(Batch, batch);

    static const char* const names[] = {
        "CURRENT", "LOCK",   "LOG",   "LOG.old",     "MANIFEST-", "MANIFEST-7",
        "12.log",  "0.sst",  "9.ldb", "100.dbtmp",   "12.lo",     ".log",
        "CURREN",  "LOGS",   "",      "MANIFEST-3x", "18446744073709551616.log"};
    std::string name = names[Below(sizeof(names) / sizeof(names[0]))];
    BOTH(FileNames, name);
    const std::string numbered = std::to_string(rng() >> Below(64)) + name;
    BOTH(FileNames, numbered);
    if (!name.empty()) name[Below(name.size())] = 32 + Below(95);
    BOTH(FileNames, name);

    BOTH(Blocks, block, b);
    for (uint64_t damage = 1 + Below(4); damage > 0; damage--) {
      block[Below(block.size())] = Bytes(1)[0];
    }
    BOTH(Blocks, block, b);
    BOTH(Blocks, a, b);
  }
  std::printf("%llu rounds, no difference\n",
              static_cast<unsigned long long>(rounds));
}

template <typename F>
static double Nanos(F f) {
  static volatile uint32_t sink;
  int n = 0;
  std::chrono::duration<double, std::nano> spent{};
  const auto start = std::chrono::steady_clock::now();
  while (spent.count() < 2e6) {
    for (int k = 0; k < 64; k++) sink = sink + f();
    n += 64;
    spent = std::chrono::steady_clock::now() - start;
  }
  return spent.count() / n;
}

// The two sides take turns, so that a busy machine slows both.
template <typename F, typename G>
static void Time(const char* what, F before, G after) {
  double a = 1e18, b = 1e18;
  for (int run = 0; run < 200; run++) {
    a = std::min(a, Nanos(before));
    b = std::min(b, Nanos(after));
  }
  std::printf("%-34s %9.1f %9.1f\n", what, a, b);
}
#define TIME(what, f, ...)                           \
  Time(what, [&] { return before::f(__VA_ARGS__); }, \
       [&] { return after::f(__VA_ARGS__); })

static void Time() {
  std::string key = "user000000001234", big(4096, 0), varints;
  for (char& c : big) c = rng();
  for (int i = 0; i < 1000; i++) {
    uint32_t v = rng() >> (32 + Below(32));
    for (; v >= 128; v >>= 7) varints.push_back(v | 128);
    varints.push_back(v);
  }
  std::vector<std::string> keys;
  for (int i = 0; i < 100; i++) {
    keys.push_back("user" + std::to_string(100000 + 7 * i));
  }
  const std::string block = before::MakeBlock(keys, 16);
  const std::string k1 = key + std::string(8, 1), k2 = key + std::string(8, 2);
  std::printf("%-34s %9s %9s\n", "nanoseconds (best of 200)", "C++", "Proverb");
  TIME("hash a 16-byte key", TimeHash, key);
  TIME("checksum 4 KiB", TimeCrc, big);
  TIME("read 1000 varints", TimeVarints, varints);
  TIME("compare two internal keys", TimeCompare, k1, k2);
  TIME("walk a block of 100 entries", TimeWalk, block);
  TIME("seek in a block of 100 entries", TimeSeek, block, keys[61]);
  TIME("build one, 20-byte values", TimeBuild, keys, std::string(20, 'v'));
  TIME("build one, 1000-byte values", TimeBuild, keys, std::string(1000, 'v'));
  TIME("build a filter for 100 keys", TimeFilters, keys);
  TIME("log a 100-byte record", TimeLog, std::string(100, 'v'));
  TIME("log a 100 KB record", TimeLog, std::string(100000, 'v'));
  std::string batch(12, 0);
  for (const std::string& k : keys) {
    batch += std::string("\x01") + static_cast<char>(k.size()) + k;
    batch += std::string("\x14") + std::string(20, 'v');
  }
  TIME("read a batch of 100 changes", TimeBatch, batch);
}

int main(int argc, char** argv) {
  if (argc > 1 && std::string(argv[1]) == "time") {
    Time();
  } else {
    Compare(argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 20000);
  }
}

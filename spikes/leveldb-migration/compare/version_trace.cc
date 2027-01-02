// Run against the original and ported libraries. Compare every selection.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <string>
#include <vector>

#include "db/version_set.h"
#include "helpers/memenv/memenv.h"
#include "leveldb/comparator.h"
#include "leveldb/env.h"

namespace {

using namespace leveldb;

uint64_t seed = 88172645463325252ULL;

unsigned Random(unsigned bound) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed % bound;
}

class ReverseComparator : public Comparator {
 public:
  int Compare(const Slice& a, const Slice& b) const override {
    return b.compare(a);
  }
  const char* Name() const override { return "version-trace.reverse"; }
  void FindShortestSeparator(std::string*, const Slice&) const override {}
  void FindShortSuccessor(std::string*) const override {}
};

std::string Key(unsigned position, bool reverse) {
  const unsigned value = reverse ? 1023 - position : position;
  const char bytes[] = {static_cast<char>(value >> 8),
                        static_cast<char>(value & 255)};
  return std::string(bytes, sizeof(bytes));
}

void PrintFile(const FileMetaData* f) {
  std::printf(" %llu", static_cast<unsigned long long>(f->number));
}

void PrintCompaction(const char* operation, Compaction* selected) {
  std::unique_ptr<Compaction> compaction(selected);
  if (!compaction) {
    std::printf("%s none\n", operation);
    return;
  }
  std::printf("%s %d", operation, compaction->level());
  for (int which = 0; which < 2; ++which) {
    std::printf(" /");
    for (int i = 0; i < compaction->num_input_files(which); ++i) {
      PrintFile(compaction->input(which, i));
    }
  }
  std::puts("");
}

void RunVersion(bool reverse) {
  ReverseComparator reverse_cmp;
  const Comparator* comparator = reverse ? &reverse_cmp : BytewiseComparator();
  const InternalKeyComparator icmp(comparator);
  std::unique_ptr<Env> env(NewMemEnv(Env::Default()));
  Options options;
  options.env = env.get();
  options.comparator = comparator;
  VersionSet versions("version-trace", &options, nullptr, &icmp);

  VersionEdit edit;
  for (int level = 0; level < config::kNumLevels; ++level) {
    const unsigned files = Random(12);
    unsigned pos = Random(20);
    for (unsigned i = 0; i < files; ++i) {
      // L0 ranges can overlap in any order. The other levels are disjoint
      // in internal-key order and can share a user key at a boundary.
      const unsigned start = level == 0 ? Random(240) : pos;
      const unsigned end = start + 1 + Random(36);
      pos = end + Random(13);
      const InternalKey low(Key(start, reverse), 100, kTypeValue);
      const InternalKey high(Key(end, reverse), 200, kTypeValue);
      edit.AddFile(level, versions.NewFileNumber(), 1 + Random(6000000), low,
                   high);
    }
  }

  port::Mutex mutex;
  mutex.Lock();
  const Status status = versions.LogAndApply(&edit, &mutex);
  mutex.Unlock();
  if (!status.ok()) {
    std::fprintf(stderr, "%s\n", status.ToString().c_str());
    std::abort();
  }

  for (int query = 0; query < 50; ++query) {
    const int level = Random(config::kNumLevels - 1);
    const unsigned start = Random(400);
    const unsigned end = start + Random(100);
    const std::string first = Key(start, reverse);
    const std::string last = Key(end, reverse);
    const Slice lower(first);
    const Slice upper(last);
    const InternalKey low(lower, kMaxSequenceNumber, kValueTypeForSeek);
    const InternalKey high(upper, 0, kTypeDeletion);
    const bool has_lower = Random(5) != 0;
    const bool has_upper = Random(5) != 0;
    switch (Random(5)) {
      case 0:
        std::printf("overlap %d\n",
                    versions.current()->OverlapInLevel(
                        level, has_lower ? &lower : nullptr,
                        has_upper ? &upper : nullptr));
        break;
      case 1: {
        std::vector<FileMetaData*> inputs;
        versions.current()->GetOverlappingInputs(level,
                                                  has_lower ? &low : nullptr,
                                                  has_upper ? &high : nullptr,
                                                  &inputs);
        std::printf("inputs");
        for (const auto* input : inputs) {
          PrintFile(input);
        }
        std::puts("");
        break;
      }
      case 2:
        PrintCompaction("pick", versions.PickCompaction());
        break;
      case 3:
        PrintCompaction("range", versions.CompactRange(
                                     level, has_lower ? &low : nullptr,
                                     has_upper ? &high : nullptr));
        break;
      case 4:
        std::printf("memtable %d\n",
                    versions.current()->PickLevelForMemTableOutput(lower,
                                                                   upper));
        break;
    }
  }
}

}  // namespace

int main() {
  for (int round = 0; round < 2000; ++round) {
    RunVersion(round % 2 != 0);
  }
}

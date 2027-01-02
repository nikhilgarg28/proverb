// Compare the exact input, status and re-encoded result of each decode.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>

#include "db/version_edit.h"

using namespace leveldb;

static uint64_t seed = 88172645463325252ULL;
static unsigned Random(unsigned bound) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed % bound;
}

static uint64_t Number() {
  const uint64_t high = Random(1u << 31);
  const uint64_t low = Random(1u << 31);
  return ((high << 33) ^ low) >> Random(64);
}

static std::string Name() {
  std::string name;
  for (unsigned n = Random(20); n > 0; --n) {
    name.push_back('a' + Random(26));
  }
  return name;
}

static InternalKey Key(ValueType type) {
  const std::string name = Name();
  const SequenceNumber sequence = Random(1000);
  return InternalKey(name, sequence, type);
}

static void WriteField(const std::string& bytes) {
  uint64_t size = bytes.size();
  unsigned char length[8];
  for (auto& byte : length) {
    byte = static_cast<unsigned char>(size);
    size >>= 8;
  }
  if (std::fwrite(length, 1, sizeof(length), stdout) != sizeof(length) ||
      std::fwrite(bytes.data(), 1, bytes.size(), stdout) != bytes.size()) {
    std::perror("write manifest trace");
    std::exit(1);
  }
}

static bool Trace(const std::string& input, bool round_trip = false) {
  VersionEdit output;
  const Status status = output.DecodeFrom(input);
  std::string encoded;
  output.EncodeTo(&encoded);
  if (round_trip && (!status.ok() || input != encoded)) {
    std::fprintf(stderr, "manifest fixture failed to round-trip\n");
    std::exit(1);
  }
  WriteField(input);
  WriteField(status.ToString());
  WriteField(encoded);
  return status.ok();
}

int main() {
  // A comparator name may look like another field in the debug rendering.
  VersionEdit name_only;
  name_only.SetComparatorName("A\n  LogNumber: 2");
  VersionEdit with_log;
  with_log.SetComparatorName("A");
  with_log.SetLogNumber(2);
  std::string name_bytes, log_bytes;
  name_only.EncodeTo(&name_bytes);
  with_log.EncodeTo(&log_bytes);
  unsigned ok = Trace(name_bytes, true);
  ok += Trace(log_bytes, true);
  unsigned bad = 0;

  for (int round = 0; round < 1000000; ++round) {
    VersionEdit edit;
    for (unsigned fields = Random(8); fields > 0; --fields) {
      switch (Random(8)) {
        case 0: edit.SetComparatorName(Name()); break;
        case 1: edit.SetLogNumber(Number()); break;
        case 2: edit.SetPrevLogNumber(Number()); break;
        case 3: edit.SetNextFile(Number()); break;
        case 4: edit.SetLastSequence(Number()); break;
        case 5: {
          const int level = Random(7);
          edit.SetCompactPointer(level, Key(kTypeValue));
          break;
        }
        case 6: {
          const int level = Random(7);
          edit.RemoveFile(level, Number());
          break;
        }
        default: {
          const int level = Random(7);
          const uint64_t file = Number();
          const uint64_t size = Number();
          const InternalKey smallest = Key(kTypeValue);
          const InternalKey largest = Key(kTypeDeletion);
          edit.AddFile(level, file, size, smallest, largest);
          break;
        }
      }
    }

    std::string input;
    edit.EncodeTo(&input);
    for (unsigned damage = Random(4); damage > 0 && !input.empty(); --damage) {
      const unsigned kind = Random(4);
      const size_t offset = Random(input.size());
      switch (kind) {
        case 0: input[offset] = static_cast<char>(Random(256)); break;
        case 1: input.resize(offset); break;
        case 2: input.insert(offset, 1, static_cast<char>(Random(256))); break;
        default: input[offset] = static_cast<char>(Random(12)); break;
      }
    }

    if (Trace(input)) {
      ++ok;
    } else {
      ++bad;
    }
  }

  if (std::fflush(stdout) != 0) {
    std::perror("write manifest trace");
    return 1;
  }
  std::fprintf(stderr, "ok %u corrupt %u\n", ok, bad);
}

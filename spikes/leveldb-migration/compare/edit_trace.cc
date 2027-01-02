// Decodes random, damaged and truncated manifest records and prints a hash of
// every status and result. Run it against LevelDB with and without the change
// to db/version_edit.cc; the output must be the same.
#include <cstdio>
#include <string>

#include "db/version_edit.h"

using namespace leveldb;

static unsigned long long s = 88172645463325252ULL;
static unsigned rnd(unsigned n) {
  s ^= s << 13;
  s ^= s >> 7;
  s ^= s << 17;
  return s % n;
}

static uint64_t Number() {
  uint64_t v = (static_cast<uint64_t>(rnd(1u << 31)) << 33) ^ rnd(1u << 31);
  return v >> rnd(64);
}

static std::string Name() {
  std::string r;
  for (int n = rnd(20); n > 0; n--) r.push_back('a' + rnd(26));
  return r;
}

int main() {
  unsigned long long mix = 0;
  long ok = 0, bad = 0;
  for (int round = 0; round < 1000000; round++) {
    VersionEdit edit;
    for (int fields = rnd(8); fields > 0; fields--) {
      switch (rnd(8)) {
        case 0: edit.SetComparatorName(Name()); break;
        case 1: edit.SetLogNumber(Number()); break;
        case 2: edit.SetPrevLogNumber(Number()); break;
        case 3: edit.SetNextFile(Number()); break;
        case 4: edit.SetLastSequence(Number()); break;
        case 5: edit.SetCompactPointer(rnd(7), InternalKey(Name(), rnd(1000), kTypeValue)); break;
        case 6: edit.RemoveFile(rnd(7), Number()); break;
        default:
          edit.AddFile(rnd(7), Number(), Number(), InternalKey(Name(), rnd(1000), kTypeValue),
                       InternalKey(Name(), rnd(1000), kTypeDeletion));
      }
    }
    std::string bytes;
    edit.EncodeTo(&bytes);
    for (int damage = rnd(4); damage > 0 && !bytes.empty(); damage--) {
      switch (rnd(4)) {
        case 0: bytes[rnd(bytes.size())] = static_cast<char>(rnd(256)); break;
        case 1: bytes.resize(rnd(bytes.size())); break;
        case 2: bytes.insert(rnd(bytes.size()), 1, static_cast<char>(rnd(256))); break;
        default: bytes[rnd(bytes.size())] = static_cast<char>(rnd(12)); break;
      }
    }
    VersionEdit out;
    Status status = out.DecodeFrom(bytes);
    (status.ok() ? ok : bad)++;
    std::string seen = status.ToString() + out.DebugString();
    for (unsigned char c : seen) mix = mix * 1099511628211ULL + c;
  }
  printf("ok %ld corrupt %ld mix %llu\n", ok, bad, mix);
}

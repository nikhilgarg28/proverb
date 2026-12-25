// How LevelDB's C++ calls its Proverb half. leveldb_prvb.h is the header that
// the Proverb compiler writes for every `extern fn` under this directory.

#ifndef STORAGE_LEVELDB_UTIL_PROVERB_H_
#define STORAGE_LEVELDB_UTIL_PROVERB_H_

#include "leveldb_prvb.h"

namespace leveldb {

// A Proverb byte slice is a `uint8_t` pointer and a length.
inline const uint8_t* In(const char* p) {
  return reinterpret_cast<const uint8_t*>(p);
}
inline uint8_t* Out(char* p) { return reinterpret_cast<uint8_t*>(p); }

}  // namespace leveldb

#endif  // STORAGE_LEVELDB_UTIL_PROVERB_H_

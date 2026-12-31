// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "util/hash.h"

#include "util/proverb.h"

namespace leveldb {

uint32_t Hash(const char* data, size_t n, uint32_t seed) {
  return hash_bytes(In(data), n, seed);
}

}  // namespace leveldb

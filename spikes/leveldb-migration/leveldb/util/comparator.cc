// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "leveldb/comparator.h"

#include <algorithm>
#include <cstdint>
#include <string>
#include <type_traits>

#include "leveldb/slice.h"
#include "util/logging.h"
#include "util/no_destructor.h"
#include "util/proverb.h"

namespace leveldb {

Comparator::~Comparator() = default;

namespace {
class BytewiseComparatorImpl : public Comparator {
 public:
  BytewiseComparatorImpl() = default;

  const char* Name() const override { return "leveldb.BytewiseComparator"; }

  int Compare(const Slice& a, const Slice& b) const override {
    return a.compare(b);
  }

  void FindShortestSeparator(std::string* start,
                             const Slice& limit) const override {
    if (start->empty()) return;
    const size_t old = start->size();
    start->resize(comparator_shorten(Out(&(*start)[0]), start->size(),
                                     In(limit.data()), limit.size()));
    assert(start->size() == old || Compare(*start, limit) < 0);
    (void)old;
  }

  void FindShortSuccessor(std::string* key) const override {
    if (key->empty()) return;
    key->resize(comparator_successor(Out(&(*key)[0]), key->size()));
  }
};
}  // namespace

const Comparator* BytewiseComparator() {
  static NoDestructor<BytewiseComparatorImpl> singleton;
  return singleton.get();
}

}  // namespace leveldb

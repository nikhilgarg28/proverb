// Copyright (c) 2012 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "table/filter_block.h"

#include <string>
#include <vector>

#include "leveldb/filter_policy.h"
#include "table/filter_policy_c.h"
#include "util/proverb.h"

namespace leveldb {

// See doc/table_format.md for an explanation of the filter block format.

static const filter_policy* AsC(const FilterPolicy* policy) {
  return reinterpret_cast<const filter_policy*>(policy);
}

FilterBlockBuilder::FilterBlockBuilder(const FilterPolicy* policy)
    : policy_(policy), rep_(filter_builder_new()) {}

FilterBlockBuilder::~FilterBlockBuilder() { filter_builder_free(rep_); }

void FilterBlockBuilder::StartBlock(uint64_t block_offset) {
  filter_builder_start_block(rep_, AsC(policy_), block_offset);
}

void FilterBlockBuilder::AddKey(const Slice& key) {
  filter_builder_add(rep_, In(key.data()), key.size());
}

Slice FilterBlockBuilder::Finish() {
  return Slice(*reinterpret_cast<const std::string*>(
      filter_builder_finish(rep_, AsC(policy_))));
}

FilterBlockReader::FilterBlockReader(const FilterPolicy* policy,
                                     const Slice& contents)
    : policy_(policy), data_(nullptr), offset_(nullptr), num_(0), base_lg_(0) {
  const FilterShape shape =
      filter_block_shape(In(contents.data()), contents.size());
  data_ = contents.data();
  offset_ = data_ + shape.offsets;
  num_ = shape.count;
  base_lg_ = shape.base_lg;
}

bool FilterBlockReader::KeyMayMatch(uint64_t block_offset, const Slice& key) {
  if (num_ == 0) return true;  // Errors are treated as potential matches
  // What Proverb knew about these numbers did not survive being stored in a C++
  // object, so filter_block_find() checks them again.
  const size_t offsets = offset_ - data_;
  const FilterShape shape = {offsets, num_, static_cast<uint8_t>(base_lg_)};
  const FilterRange r = filter_block_find(
      In(data_), offsets + num_ * 4 + 4, shape, block_offset);
  if (!r.ask) return r.present;
  return policy_->KeyMayMatch(key, Slice(data_ + r.start, r.len));
}

}  // namespace leveldb

// The parts of C++ that the builder calls. LevelDB is built without
// exceptions, so none can reach Proverb.

static std::string* AsCpp(cxx_string* s) {
  return reinterpret_cast<std::string*>(s);
}

void filter_policy_create(const filter_policy* policy, const uint8_t* keys,
                          size_t keys_len, const size_t* starts,
                          size_t starts_len, cxx_string* out) {
  std::vector<leveldb::Slice> slices;
  slices.reserve(starts_len);
  for (size_t i = 0; i + 1 < starts_len; i++) {
    slices.emplace_back(reinterpret_cast<const char*>(keys) + starts[i],
                        starts[i + 1] - starts[i]);
  }
  reinterpret_cast<const leveldb::FilterPolicy*>(policy)->CreateFilter(
      slices.data(), static_cast<int>(slices.size()), AsCpp(out));
}

cxx_string* cxx_string_new() {
  return reinterpret_cast<cxx_string*>(new std::string);
}

void cxx_string_free(cxx_string* s) { delete AsCpp(s); }

size_t cxx_string_size(const cxx_string* s) {
  return reinterpret_cast<const std::string*>(s)->size();
}

void cxx_string_append(cxx_string* s, const uint8_t* bytes,
                       size_t len) {
  AsCpp(s)->append(reinterpret_cast<const char*>(bytes), len);
}

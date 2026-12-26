// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "util/logging.h"

#include "leveldb/env.h"
#include "leveldb/slice.h"
#include "util/proverb.h"

namespace leveldb {

void AppendNumberTo(std::string* str, uint64_t num) {
  char buf[20];
  const size_t start = logging_put_decimal(Out(buf), sizeof(buf), num);
  str->append(buf + start, sizeof(buf) - start);
}

void AppendEscapedStringTo(std::string* str, const Slice& value) {
  const size_t old = str->size();
  str->resize(old + 4 * value.size());
  char* dst = &(*str)[old];
  str->resize(old + logging_escape(Out(dst), 4 * value.size(),
                                   In(value.data()), value.size()));
}

std::string NumberToString(uint64_t num) {
  std::string r;
  AppendNumberTo(&r, num);
  return r;
}

std::string EscapeString(const Slice& value) {
  std::string r;
  AppendEscapedStringTo(&r, value);
  return r;
}

bool ConsumeDecimalNumber(Slice* in, uint64_t* val) {
  const Decimal r = logging_get_decimal(In(in->data()), in->size());
  if (!r.fits) return false;
  *val = r.value;
  in->remove_prefix(r.len);
  return r.len != 0;
}

}  // namespace leveldb

// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "util/coding.h"

#include "util/proverb.h"

namespace leveldb {

void PutFixed32(std::string* dst, uint32_t value) {
  char buf[sizeof(value)];
  EncodeFixed32(buf, value);
  dst->append(buf, sizeof(buf));
}

void PutFixed64(std::string* dst, uint64_t value) {
  char buf[sizeof(value)];
  EncodeFixed64(buf, value);
  dst->append(buf, sizeof(buf));
}

char* EncodeVarint32(char* dst, uint32_t v) {
  // `dst` comes without a length. Its caller promises that it holds `v`.
  return dst + coding_put_varint(Out(dst), coding_varint_length(v), v);
}

void PutVarint32(std::string* dst, uint32_t v) {
  char buf[5];
  dst->append(buf, coding_put_varint(Out(buf), sizeof(buf), v));
}

char* EncodeVarint64(char* dst, uint64_t v) {
  return dst + coding_put_varint(Out(dst), coding_varint_length(v), v);
}

void PutVarint64(std::string* dst, uint64_t v) {
  char buf[10];
  dst->append(buf, coding_put_varint(Out(buf), sizeof(buf), v));
}

void PutLengthPrefixedSlice(std::string* dst, const Slice& value) {
  PutVarint32(dst, value.size());
  dst->append(value.data(), value.size());
}

int VarintLength(uint64_t v) {
  return static_cast<int>(coding_varint_length(v));
}

const char* GetVarint32PtrFallback(const char* p, const char* limit,
                                   uint32_t* value) {
  if (p >= limit) return nullptr;
  const Varint32 r = coding_get_varint32(In(p), limit - p);
  if (r.len == 0) return nullptr;
  *value = r.value;
  return p + r.len;
}

bool GetVarint32(Slice* input, uint32_t* value) {
  const Varint32 r = coding_get_varint32(In(input->data()), input->size());
  if (r.len == 0) return false;
  *value = r.value;
  input->remove_prefix(r.len);
  return true;
}

const char* GetVarint64Ptr(const char* p, const char* limit, uint64_t* value) {
  if (p >= limit) return nullptr;
  const Varint64 r = coding_get_varint64(In(p), limit - p);
  if (r.len == 0) return nullptr;
  *value = r.value;
  return p + r.len;
}

bool GetVarint64(Slice* input, uint64_t* value) {
  const Varint64 r = coding_get_varint64(In(input->data()), input->size());
  if (r.len == 0) return false;
  *value = r.value;
  input->remove_prefix(r.len);
  return true;
}

bool GetLengthPrefixedSlice(Slice* input, Slice* result) {
  const Prefixed r = coding_get_prefixed(In(input->data()), input->size());
  input->remove_prefix(r.start);
  if (!r.ok) return false;
  *result = Slice(input->data(), r.len);
  input->remove_prefix(r.len);
  return true;
}

}  // namespace leveldb

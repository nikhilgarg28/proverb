// Copyright (c) 2011 The LevelDB Authors. All rights reserved.
// Use of this source code is governed by a BSD-style license that can be
// found in the LICENSE file. See the AUTHORS file for names of contributors.

#include "db/log_writer.h"

#include <cstdint>

#include "db/log_writer_c.h"
#include "leveldb/env.h"
#include "util/crc32c.h"
#include "util/proverb.h"

struct log_sink {
  leveldb::WritableFile* file;
  leveldb::Status status;  // Of the last write
};

namespace leveldb {
namespace log {

Writer::Writer(WritableFile* dest) : dest_(dest), block_offset_(0) {}

Writer::Writer(WritableFile* dest, uint64_t dest_length)
    : dest_(dest), block_offset_(dest_length % kBlockSize) {}

Writer::~Writer() = default;

Status Writer::AddRecord(const Slice& slice) {
  log_sink sink = {dest_, Status()};
  block_offset_ =
      log_add_record(&sink, block_offset_, In(slice.data()), slice.size());
  return sink.status;
}

}  // namespace log
}  // namespace leveldb

// The parts of C++ that log_add_record() calls.

bool log_sink_append(log_sink* to, const uint8_t* bytes, size_t len) {
  to->status = to->file->Append(
      leveldb::Slice(reinterpret_cast<const char*>(bytes), len));
  return to->status.ok();
}

bool log_sink_flush(log_sink* to) {
  to->status = to->file->Flush();
  return to->status.ok();
}

uint32_t log_checksum(uint8_t kind, const uint8_t* bytes, size_t len) {
  const char type = static_cast<char>(kind);
  return leveldb::crc32c::Mask(leveldb::crc32c::Extend(
      leveldb::crc32c::Value(&type, 1), reinterpret_cast<const char*>(bytes),
      len));
}

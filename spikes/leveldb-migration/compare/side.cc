// Runs every function that moved to Proverb on one input, and writes down all
// that a caller could see. compare.sh compiles this file twice: against
// LevelDB as it was, with -Dleveldb=original, and against the ported one.

#include "side.h"

#include <algorithm>
#include <memory>

#include "db/dbformat.h"
#include "db/filename.h"
#include "db/log_reader.h"
#include "db/log_writer.h"
#include "db/write_batch_internal.h"
#include "leveldb/comparator.h"
#include "leveldb/env.h"
#include "leveldb/filter_policy.h"
#include "leveldb/iterator.h"
#include "leveldb/options.h"
#include "leveldb/write_batch.h"
#include "table/block.h"
#include "table/block_builder.h"
#include "table/filter_block.h"
#include "table/format.h"
#include "util/coding.h"
#include "util/crc32c.h"
#include "util/hash.h"
#include "util/logging.h"

using namespace leveldb;

namespace SIDE {

static void Note(std::string* out, uint64_t v) {
  out->append(std::to_string(v)).push_back(' ');
}
static void Note(std::string* out, const Slice& s) {
  Note(out, s.size());
  out->append(s.data(), s.size()).push_back(' ');
}

void Numbers(const std::string& in, std::string* out) {
  const Slice all(in);
  Note(out, Hash(in.data(), in.size(), 0xbc9f1d34));
  Note(out, crc32c::Extend(in.size(), in.data(), in.size()));
  uint32_t v32 = 0;
  uint64_t v64 = 0;
  Slice rest = all, part;
  while (GetVarint32(&rest, &v32)) Note(out, v32);
  rest = all;
  while (GetVarint64(&rest, &v64)) Note(out, v64);
  Note(out, rest);
  rest = all;
  while (GetLengthPrefixedSlice(&rest, &part)) Note(out, part);
  Note(out, rest);
  rest = all;
  Note(out, ConsumeDecimalNumber(&rest, &v64));
  Note(out, v64);
  Note(out, rest);
  Note(out, EscapeString(all));
  std::string s;
  PutVarint32(&s, v32);
  PutVarint64(&s, v64);
  Note(out, VarintLength(v64));
  AppendNumberTo(&s, v64);
  char buf[10];
  s.append(buf, EncodeVarint32(buf, v32) - buf);
  s.append(buf, EncodeVarint64(buf, v64) - buf);
  Note(out, s);
}

void Keys(const std::string& a, const std::string& b, std::string* out) {
  const Comparator* bytes = BytewiseComparator();
  const InternalKeyComparator internal(bytes);
  std::string s = a;
  bytes->FindShortestSeparator(&s, b);
  Note(out, s);
  s = a;
  bytes->FindShortSuccessor(&s);
  Note(out, s);
  if (a.size() >= 8 && b.size() >= 8) {
    Note(out, internal.Compare(a, b) + 1);
    s = a;
    if (internal.Compare(a, b) < 0) internal.FindShortestSeparator(&s, b);
    Note(out, s);
    s = a;
    internal.FindShortSuccessor(&s);
    Note(out, s);
  }
}

void Filters(const std::string& a, const std::string& b, uint64_t n,
             std::string* out) {
  std::unique_ptr<const FilterPolicy> bloom(NewBloomFilterPolicy(n % 40));
  Slice keys[2] = {a, b};
  std::string filter;
  bloom->CreateFilter(keys, 2, &filter);
  Note(out, filter);
  Note(out, bloom->KeyMayMatch(a, filter));
  Note(out, bloom->KeyMayMatch(b, a));
  // The last byte is a shift count, which C++ only defines below 64.
  std::string block = a;
  if (!block.empty()) block.back() &= 63;
  FilterBlockReader reader(bloom.get(), block);
  for (uint64_t offset : {uint64_t{0}, uint64_t{5000}, n}) {
    Note(out, reader.KeyMayMatch(offset, b));
  }
}

void Handles(const std::string& in, std::string* out) {
  Slice rest(in);
  Footer footer;
  Note(out, footer.DecodeFrom(&rest).ToString());
  Note(out, rest);
  rest = in;
  BlockHandle handle;
  if (handle.DecodeFrom(&rest).ok()) {
    Note(out, handle.offset());
    Note(out, handle.size());
    Note(out, rest);
  }
}

std::string MakeBlock(const std::vector<std::string>& keys, int interval) {
  Options options;
  options.block_restart_interval = interval;
  leveldb::BlockBuilder builder(&options);
  for (const std::string& k : keys) builder.Add(k, k);
  return builder.Finish().ToString();
}

std::string MakeFilters(const std::vector<std::string>& keys,
                        const std::vector<uint64_t>& blocks) {
  std::unique_ptr<const FilterPolicy> bloom(NewBloomFilterPolicy(10));
  leveldb::FilterBlockBuilder builder(bloom.get());
  size_t next = 0;
  for (size_t i = 0; i < blocks.size(); i++) {
    builder.StartBlock(blocks[i]);
    const size_t end = keys.size() * (i + 1) / blocks.size();
    for (; next < end; next++) builder.AddKey(keys[next]);
  }
  return builder.Finish().ToString();
}

namespace {
// Files in memory. Writing fails once the file has "room" bytes.
struct Sink : public WritableFile {
  std::string* bytes;
  size_t room;
  Status Append(const Slice& s) override {
    if (bytes->size() + s.size() > room) return Status::IOError("full");
    bytes->append(s.data(), s.size());
    return Status::OK();
  }
  Status Close() override { return Status::OK(); }
  Status Flush() override { return Status::OK(); }
  Status Sync() override { return Status::OK(); }
};
struct Source : public SequentialFile {
  Slice rest;
  Status Read(size_t n, Slice* result, char* scratch) override {
    *result = Slice(rest.data(), std::min(n, rest.size()));
    rest.remove_prefix(result->size());
    return Status::OK();
  }
  Status Skip(uint64_t n) override {
    rest.remove_prefix(std::min<uint64_t>(n, rest.size()));
    return Status::OK();
  }
};
struct Drops : public log::Reader::Reporter {
  std::string* out;
  void Corruption(size_t bytes, const Status& s) override {
    Note(out, bytes);
    Note(out, s.ToString());
  }
};
struct Changes : public WriteBatch::Handler {
  std::string* out;
  void Put(const Slice& key, const Slice& value) override {
    Note(out, key);
    Note(out, value);
  }
  void Delete(const Slice& key) override { Note(out, key); }
};
}  // namespace

std::string MakeLog(const std::vector<std::string>& records, uint64_t before,
                    uint64_t room) {
  std::string log(before, 0);
  Sink sink;
  sink.bytes = &log;
  sink.room = room;
  log::Writer writer(&sink, before);
  std::string results;
  for (const std::string& r : records) {
    Note(&results, writer.AddRecord(r).ToString());
  }
  return log + results;
}

void ReadLog(const std::string& log, uint64_t from, std::string* out) {
  Source source;
  source.rest = log;
  Drops drops;
  drops.out = out;
  log::Reader reader(&source, &drops, true, from);
  Slice record;
  std::string scratch;
  while (reader.ReadRecord(&record, &scratch)) {
    Note(out, record);
    Note(out, reader.LastRecordOffset());
  }
}

void Batch(const std::string& in, std::string* out) {
  WriteBatch batch;
  WriteBatchInternal::SetContents(&batch, in);
  Changes changes;
  changes.out = out;
  Note(out, batch.Iterate(&changes).ToString());
}

void FileNames(const std::string& in, std::string* out) {
  uint64_t number = 0;
  FileType type = kLogFile;
  Note(out, ParseFileName(in, &number, &type));
  Note(out, number);
  Note(out, type);
}

static void Walk(Iterator* it, std::string* out, bool forward) {
  for (int i = 0; i < 100 && it->Valid(); i++) {
    Note(out, it->key());
    Note(out, it->value());
    forward ? it->Next() : it->Prev();
  }
  Note(out, it->status().ToString());
}

void Blocks(const std::string& in, const std::string& target,
            std::string* out) {
  BlockContents contents = {Slice(in), false, false};
  Block block(contents);
  std::unique_ptr<Iterator> it(block.NewIterator(BytewiseComparator()));
  it->SeekToFirst();
  Walk(it.get(), out, true);
  it->SeekToLast();
  Walk(it.get(), out, false);
  it->Seek(target);
  Walk(it.get(), out, true);
  it->Seek(target);
  Walk(it.get(), out, false);
}

uint32_t TimeHash(const std::string& s) { return Hash(s.data(), s.size(), 1); }
uint32_t TimeCrc(const std::string& s) {
  return crc32c::Value(s.data(), s.size());
}
uint32_t TimeVarints(const std::string& s) {
  Slice rest(s);
  uint32_t v, sum = 0;
  while (GetVarint32(&rest, &v)) sum += v;
  return sum;
}
uint32_t TimeBuild(const std::vector<std::string>& keys,
                   const std::string& value) {
  static const Options options;
  static leveldb::BlockBuilder builder(&options);
  builder.Reset();
  for (const std::string& k : keys) builder.Add(k, value);
  return builder.Finish().size();
}

uint32_t TimeLog(const std::string& record) {
  static std::string log;
  static Sink sink;
  sink.bytes = &log;
  sink.room = 1 << 20;
  static log::Writer writer(&sink);
  if (log.size() + 2 * record.size() + 100 > sink.room) log.clear();
  return writer.AddRecord(record).ok();
}

uint32_t TimeBatch(const std::string& batch) {
  struct Count : public WriteBatch::Handler {
    uint32_t n = 0;
    void Put(const Slice& k, const Slice& v) override { n += k.size(); }
    void Delete(const Slice& k) override { n++; }
  } count;
  static WriteBatch b;
  WriteBatchInternal::SetContents(&b, batch);
  b.Iterate(&count);
  return count.n;
}

uint32_t TimeFilters(const std::vector<std::string>& keys) {
  static const std::unique_ptr<const FilterPolicy> bloom(
      NewBloomFilterPolicy(10));
  leveldb::FilterBlockBuilder builder(bloom.get());
  builder.StartBlock(0);
  for (const std::string& k : keys) builder.AddKey(k);
  return builder.Finish().size();
}

uint32_t TimeWalk(const std::string& s) {
  BlockContents contents = {Slice(s), false, false};
  Block block(contents);
  std::unique_ptr<Iterator> it(block.NewIterator(BytewiseComparator()));
  uint32_t n = 0;
  for (it->SeekToFirst(); it->Valid(); it->Next()) n += it->value().size();
  return n;
}
uint32_t TimeSeek(const std::string& s, const std::string& target) {
  BlockContents contents = {Slice(s), false, false};
  Block block(contents);
  std::unique_ptr<Iterator> it(block.NewIterator(BytewiseComparator()));
  it->Seek(target);
  return it->Valid();
}
uint32_t TimeCompare(const std::string& a, const std::string& b) {
  static const InternalKeyComparator* internal =
      new InternalKeyComparator(BytewiseComparator());
  return internal->Compare(a, b);
}

}  // namespace SIDE

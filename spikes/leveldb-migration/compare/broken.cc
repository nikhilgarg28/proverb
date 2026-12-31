// Damaged input that the original LevelDB reads past the end of. broken.sh
// builds this once against each version, with the address sanitizer.

#include <cstdio>
#include <cstring>
#include <memory>

#include "db/dbformat.h"
#include "leveldb/comparator.h"
#include "leveldb/env.h"
#include "leveldb/filter_policy.h"
#include "leveldb/iterator.h"
#include "leveldb/options.h"
#include "leveldb/table.h"
#include "table/block.h"
#include "table/block_builder.h"
#include "table/filter_block.h"
#include "table/format.h"
#include "util/coding.h"

using namespace leveldb;

// A copy on the heap, so that the sanitizer sees a read past its end.
struct Bytes {
  explicit Bytes(const Slice& s) : p(new char[s.size()]), n(s.size()) {
    std::memcpy(p.get(), s.data(), n);
  }
  Slice slice() const { return Slice(p.get(), n); }
  std::unique_ptr<char[]> p;
  size_t n;
};

struct StringFile : RandomAccessFile {
  explicit StringFile(std::string s) : contents(std::move(s)) {}
  Status Read(uint64_t offset, size_t n, Slice* result,
              char* scratch) const override {
    if (offset > contents.size()) return Status::IOError("past the end");
    n = std::min<size_t>(n, contents.size() - offset);
    std::memcpy(scratch, contents.data() + offset, n);
    *result = Slice(scratch, n);
    return Status::OK();
  }
  std::string contents;
};

// A table block whose keys are too short to be internal keys.
static void ShortKey() {
  Options options;
  options.block_restart_interval = 1;
  leveldb::BlockBuilder builder(&options);
  for (const char* k : {"a", "b", "c"}) builder.Add(k, "value");
  Bytes data(builder.Finish());
  BlockContents contents = {data.slice(), false, false};
  Block block(contents);
  InternalKeyComparator internal(BytewiseComparator());
  std::unique_ptr<Iterator> it(block.NewIterator(&internal));
  InternalKey target(std::string(200, 'b'), 1, kTypeValue);
  it->Seek(target.Encode());
  std::printf("status %s\n", it->status().ToString().c_str());
}

// A table file whose footer says that a block is 2^64 - 3 bytes long.
static void HugeBlock() {
  std::string file(100, 'x'), footer;
  PutVarint64(&footer, 0);
  PutVarint64(&footer, 10);
  PutVarint64(&footer, 0);
  PutVarint64(&footer, ~uint64_t{0} - 2);
  footer.resize(40);
  PutFixed64(&footer, kTableMagicNumber);
  StringFile source(file + footer);
  Table* table = nullptr;
  Status s = Table::Open(Options(), &source, source.contents.size(), &table);
  std::printf("status %s\n", s.ToString().c_str());
  delete table;
}

// A filter block whose last byte asks for a shift by 200 bits.
static void HugeShift() {
  std::unique_ptr<const FilterPolicy> bloom(NewBloomFilterPolicy(10));
  leveldb::FilterBlockBuilder builder(bloom.get());
  builder.StartBlock(0);
  builder.AddKey("key");
  std::string data = builder.Finish().ToString();
  data.back() = static_cast<char>(200);
  FilterBlockReader reader(bloom.get(), data);
  std::printf("may match: %d\n", reader.KeyMayMatch(4096, "key"));
}

int main(int, char** argv) {
  const std::string what = argv[1];
  if (what == "short-key") ShortKey();
  if (what == "huge-block") HugeBlock();
  if (what == "huge-shift") HugeShift();
}

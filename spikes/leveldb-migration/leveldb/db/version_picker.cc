#include "db/version_picker.h"

#include "db/version_picker_c.h"
#include "db/version_set.h"
#include "leveldb_prvb.h"

struct version_files {
  const leveldb::InternalKeyComparator& icmp;
  const std::vector<leveldb::FileMetaData*>& files;
};

struct version_input_range {
  bool has_lower;
  bool has_upper;
  leveldb::Slice lower;
  leveldb::Slice upper;
};

struct version_input_output {
  std::vector<size_t> indices;
};

struct version_boundary_key {
  const leveldb::InternalKey& largest;
};

size_t version_files_count(const version_files* files) {
  return files->files.size();
}

int32_t version_compare_largest(const version_files* files, size_t i,
                                const uint8_t* key, size_t key_len) {
  return files->icmp.Compare(
      files->files[i]->largest.Encode(),
      leveldb::Slice(reinterpret_cast<const char*>(key), key_len));
}

static leveldb::Slice UserKey(const leveldb::FileMetaData& file, bool largest) {
  return (largest ? file.largest : file.smallest).user_key();
}

int32_t version_compare_lower(const version_files* files,
                              const version_input_range* range, size_t i,
                              size_t bound, bool largest) {
  if (!range->has_lower) return 0;
  const leveldb::Slice lower = bound == files->files.size()
                                  ? range->lower
                                  : files->files[bound]->smallest.user_key();
  return files->icmp.user_comparator()->Compare(
      UserKey(*files->files[i], largest), lower);
}

int32_t version_compare_upper(const version_files* files,
                              const version_input_range* range, size_t i,
                              size_t bound, bool largest) {
  if (!range->has_upper) return 0;
  const leveldb::Slice upper = bound == files->files.size()
                                  ? range->upper
                                  : files->files[bound]->largest.user_key();
  return files->icmp.user_comparator()->Compare(
      UserKey(*files->files[i], largest), upper);
}

void version_clear_inputs(version_input_output* out) { out->indices.clear(); }

void version_add_input(version_input_output* out, size_t i) {
  out->indices.push_back(i);
}

bool version_is_boundary(const version_files* files,
                         const version_boundary_key* key, size_t i) {
  const auto& smallest = files->files[i]->smallest;
  return files->icmp.Compare(smallest, key->largest) > 0 &&
         files->icmp.user_comparator()->Compare(smallest.user_key(),
                                               key->largest.user_key()) == 0;
}

int32_t version_compare_starts(const version_files* files, size_t i,
                               size_t j) {
  return files->icmp.Compare(files->files[i]->smallest,
                             files->files[j]->smallest);
}

namespace leveldb {

static const uint8_t* Bytes(const Slice& s) {
  return reinterpret_cast<const uint8_t*>(s.data());
}

int FindFile(const InternalKeyComparator& icmp,
             const std::vector<FileMetaData*>& files, const Slice& key) {
  const version_files view{icmp, files};
  return static_cast<int>(version_find_file(&view, Bytes(key), key.size()));
}

bool SomeFileOverlapsRange(const InternalKeyComparator& icmp,
                           bool disjoint_sorted_files,
                           const std::vector<FileMetaData*>& files,
                           const Slice* smallest_user_key,
                           const Slice* largest_user_key) {
  const version_files view{icmp, files};
  const version_input_range range{
      smallest_user_key != nullptr, largest_user_key != nullptr,
      smallest_user_key == nullptr ? Slice() : *smallest_user_key,
      largest_user_key == nullptr ? Slice() : *largest_user_key};
  InternalKey seek;
  Slice encoded;
  if (disjoint_sorted_files && smallest_user_key != nullptr) {
    seek = InternalKey(*smallest_user_key, kMaxSequenceNumber, kValueTypeForSeek);
    encoded = seek.Encode();
  }
  return version_range_overlaps(&view, &range, disjoint_sorted_files,
                                Bytes(encoded), encoded.size());
}

void CollectOverlappingInputs(const InternalKeyComparator& icmp,
                              const std::vector<FileMetaData*>& files,
                              bool expand, const InternalKey* begin,
                              const InternalKey* end,
                              std::vector<FileMetaData*>* inputs) {
  const version_files view{icmp, files};
  const version_input_range range{
      begin != nullptr, end != nullptr,
      begin == nullptr ? Slice() : begin->user_key(),
      end == nullptr ? Slice() : end->user_key()};
  inputs->clear();
  version_input_output out;
  version_collect_inputs(&view, &range, &out, expand);
  inputs->reserve(out.indices.size());
  for (const size_t i : out.indices) {
    inputs->push_back(files.at(i));
  }
}

FileMetaData* PickCompactionFile(const InternalKeyComparator& icmp,
                                const std::vector<FileMetaData*>& files,
                                const Slice& cursor) {
  const version_files view{icmp, files};
  return files[version_pick_after(&view, Bytes(cursor), cursor.size())];
}

FileMetaData* FindSmallestBoundaryFile(
    const InternalKeyComparator& icmp,
    const std::vector<FileMetaData*>& level_files,
    const InternalKey& largest_key) {
  const version_files view{icmp, level_files};
  const version_boundary_key key{largest_key};
  const size_t i = version_find_boundary(&view, &key);
  return i == level_files.size() ? nullptr : level_files[i];
}

}  // namespace leveldb

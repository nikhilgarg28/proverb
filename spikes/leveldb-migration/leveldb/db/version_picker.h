#ifndef STORAGE_LEVELDB_DB_VERSION_PICKER_H_
#define STORAGE_LEVELDB_DB_VERSION_PICKER_H_

#include <vector>

#include "db/dbformat.h"

namespace leveldb {

struct FileMetaData;

void CollectOverlappingInputs(const InternalKeyComparator& icmp,
                              const std::vector<FileMetaData*>& files,
                              bool expand, const InternalKey* begin,
                              const InternalKey* end,
                              std::vector<FileMetaData*>* inputs);

FileMetaData* PickCompactionFile(const InternalKeyComparator& icmp,
                                const std::vector<FileMetaData*>& files,
                                const Slice& cursor);

FileMetaData* FindSmallestBoundaryFile(
    const InternalKeyComparator& icmp,
    const std::vector<FileMetaData*>& level_files,
    const InternalKey& largest_key);

}  // namespace leveldb

#endif  // STORAGE_LEVELDB_DB_VERSION_PICKER_H_

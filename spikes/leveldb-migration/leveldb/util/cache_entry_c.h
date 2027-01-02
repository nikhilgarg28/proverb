// The C++ payload operations that util/cache.prvb calls.

#ifndef STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_
#define STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct cache_entries;  // The C++ table of payloads, indexed by Proverb slot.

bool cache_entry_matches(const struct cache_entries* entries, size_t slot,
                         const uint8_t* key, size_t key_len);
void cache_entry_delete(struct cache_entries* entries, size_t slot);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_

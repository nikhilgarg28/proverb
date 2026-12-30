// The C++ that util/cache.prvb calls, defined in cache.cc.

#ifndef STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_
#define STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct cache_entry;   // The key, value and deleter of one entry
struct cache_lookup;  // Where a lookup puts what it found

bool cache_entry_matches(const struct cache_entry* e, const uint8_t* key,
                         size_t key_len);
bool cache_entry_same_key(const struct cache_entry* a,
                          const struct cache_entry* b);
void cache_entry_set_slot(struct cache_entry* e, size_t slot);
void cache_entry_delete(struct cache_entry* e);
void cache_lookup_found(struct cache_lookup* out, const struct cache_entry* e);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_UTIL_CACHE_ENTRY_C_H_

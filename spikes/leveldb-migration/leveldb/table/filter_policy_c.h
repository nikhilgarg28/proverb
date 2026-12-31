// The C++ that table/filter_block.prvb calls, defined in filter_block.cc.

#ifndef STORAGE_LEVELDB_TABLE_FILTER_POLICY_C_H_
#define STORAGE_LEVELDB_TABLE_FILTER_POLICY_C_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct filter_policy;  // A leveldb::FilterPolicy
struct cxx_string;     // A std::string

// Adds the filter of the keys to "out". Key i is what lies between starts[i]
// and starts[i + 1] in "keys", so "starts" has one entry more than keys.
void filter_policy_create(const struct filter_policy* policy,
                          const uint8_t* keys, size_t keys_len,
                          const size_t* starts, size_t starts_len,
                          struct cxx_string* out);

struct cxx_string* cxx_string_new(void);
void cxx_string_free(struct cxx_string* s);
size_t cxx_string_size(const struct cxx_string* s);
void cxx_string_append(struct cxx_string* s, const uint8_t* bytes, size_t len);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_TABLE_FILTER_POLICY_C_H_

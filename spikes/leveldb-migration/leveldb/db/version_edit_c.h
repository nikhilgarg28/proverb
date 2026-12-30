// The C++ that db/version_edit.prvb calls, defined in version_edit.cc.

#ifndef STORAGE_LEVELDB_DB_VERSION_EDIT_C_H_
#define STORAGE_LEVELDB_DB_VERSION_EDIT_C_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct edit_fields;  // A leveldb::VersionEdit

void edit_set_comparator(struct edit_fields* e, const uint8_t* name,
                         size_t name_len);
void edit_set_log_number(struct edit_fields* e, uint64_t n);
void edit_set_prev_log_number(struct edit_fields* e, uint64_t n);
void edit_set_next_file(struct edit_fields* e, uint64_t n);
void edit_set_last_sequence(struct edit_fields* e, uint64_t n);
void edit_add_compact_pointer(struct edit_fields* e, uint32_t level,
                              const uint8_t* key, size_t key_len);
void edit_remove_file(struct edit_fields* e, uint32_t level, uint64_t number);
void edit_add_file(struct edit_fields* e, uint32_t level, uint64_t number,
                   uint64_t file_size, const uint8_t* smallest,
                   size_t smallest_len, const uint8_t* largest,
                   size_t largest_len);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_DB_VERSION_EDIT_C_H_

#ifndef STORAGE_LEVELDB_DB_VERSION_PICKER_C_H_
#define STORAGE_LEVELDB_DB_VERSION_PICKER_C_H_

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct version_files;
struct version_input_range;
struct version_input_output;
struct version_boundary_key;

size_t version_files_count(const struct version_files* files);
int32_t version_compare_largest(const struct version_files* files, size_t i,
                                const uint8_t* key, size_t key_len);
int32_t version_compare_lower(const struct version_files* files,
                              const struct version_input_range* range,
                              size_t i, size_t bound, bool largest);
int32_t version_compare_upper(const struct version_files* files,
                              const struct version_input_range* range,
                              size_t i, size_t bound, bool largest);
void version_clear_inputs(struct version_input_output* out);
void version_add_input(struct version_input_output* out, size_t i);
bool version_is_boundary(const struct version_files* files,
                         const struct version_boundary_key* key, size_t i);
int32_t version_compare_starts(const struct version_files* files, size_t i,
                               size_t j);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_DB_VERSION_PICKER_C_H_

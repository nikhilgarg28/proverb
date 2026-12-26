// The C++ that db/write_batch.prvb calls, defined in write_batch.cc.

#ifndef STORAGE_LEVELDB_DB_WRITE_BATCH_C_H_
#define STORAGE_LEVELDB_DB_WRITE_BATCH_C_H_

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct batch_handler;  // A leveldb::WriteBatch::Handler

void batch_handler_put(struct batch_handler* h, const uint8_t* key,
                       size_t key_len, const uint8_t* value, size_t value_len);
void batch_handler_delete(struct batch_handler* h, const uint8_t* key,
                          size_t key_len);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_DB_WRITE_BATCH_C_H_

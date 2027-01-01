// The C++ that db/log_writer.prvb calls, defined in log_writer.cc.

#ifndef STORAGE_LEVELDB_DB_LOG_WRITER_C_H_
#define STORAGE_LEVELDB_DB_LOG_WRITER_C_H_

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct log_sink;  // A file, and the Status of the last write to it

bool log_sink_append(struct log_sink* to, const uint8_t* bytes, size_t len);
bool log_sink_flush(struct log_sink* to);
uint32_t log_checksum(uint8_t kind, const uint8_t* bytes, size_t len);

#ifdef __cplusplus
}
#endif

#endif  // STORAGE_LEVELDB_DB_LOG_WRITER_C_H_

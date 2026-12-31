#ifndef PROVERB_449918D850513B04_H
#define PROVERB_449918D850513B04_H
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
#include <limits.h>
static_assert(CHAR_BIT == 8, "Proverb requires 8-bit bytes");
static_assert(sizeof(void *) * CHAR_BIT == 64, "Proverb target pointer width mismatch");
#if !defined(__BYTE_ORDER__) || !defined(__ORDER_LITTLE_ENDIAN__)
#error Proverb requires target byte order information
#elif __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error Proverb target byte order mismatch
#endif
typedef struct pv_449918d850513b04_s0 pv_449918d850513b04_s0;
typedef struct pv_449918d850513b04_s2 pv_449918d850513b04_s2;
typedef struct pv_449918d850513b04_s3 pv_449918d850513b04_s3;
typedef struct pv_449918d850513b04_s4 pv_449918d850513b04_s4;
typedef struct pv_449918d850513b04_s7 pv_449918d850513b04_s7;
typedef struct pv_449918d850513b04_s8 pv_449918d850513b04_s8;
typedef struct pv_449918d850513b04_s9 pv_449918d850513b04_s9;
typedef struct pv_449918d850513b04_s11 pv_449918d850513b04_s11;
typedef struct pv_449918d850513b04_s12 pv_449918d850513b04_s12;
typedef struct pv_449918d850513b04_s13 pv_449918d850513b04_s13;
typedef struct pv_449918d850513b04_s32 pv_449918d850513b04_s32;
typedef struct pv_449918d850513b04_s34 pv_449918d850513b04_s34;
typedef struct pv_449918d850513b04_s35 pv_449918d850513b04_s35;
typedef struct pv_449918d850513b04_s36 pv_449918d850513b04_s36;
typedef struct pv_449918d850513b04_s37 pv_449918d850513b04_s37;
typedef pv_449918d850513b04_s0 InternalParts;
typedef pv_449918d850513b04_s2 FileName;
typedef pv_449918d850513b04_s3 Decimal;
typedef pv_449918d850513b04_s4 LogPiece;
typedef pv_449918d850513b04_s7 BatchEnd;
typedef pv_449918d850513b04_s8 Prefixed;
typedef pv_449918d850513b04_s9 BlockShape;
typedef pv_449918d850513b04_s11 Varint32;
typedef pv_449918d850513b04_s12 BlockEntry;
typedef pv_449918d850513b04_s13 BlockStep;
typedef pv_449918d850513b04_s32 FilterShape;
typedef pv_449918d850513b04_s34 FilterRange;
typedef pv_449918d850513b04_s35 Handle;
typedef pv_449918d850513b04_s36 Varint64;
typedef pv_449918d850513b04_s37 ReadLength;
typedef uint32_t pv_449918d850513b04_t0;
typedef bool pv_449918d850513b04_t1;
typedef uint8_t pv_449918d850513b04_t4;
typedef int32_t pv_449918d850513b04_t8;
typedef uint64_t pv_449918d850513b04_t9;
typedef pv_449918d850513b04_s0 pv_449918d850513b04_t12;
typedef pv_449918d850513b04_s2 pv_449918d850513b04_t15;
typedef pv_449918d850513b04_s3 pv_449918d850513b04_t21;
typedef pv_449918d850513b04_s4 pv_449918d850513b04_t22;
typedef pv_449918d850513b04_s7 pv_449918d850513b04_t25;
typedef pv_449918d850513b04_s8 pv_449918d850513b04_t26;
typedef pv_449918d850513b04_s9 pv_449918d850513b04_t27;
typedef pv_449918d850513b04_s11 pv_449918d850513b04_t29;
typedef pv_449918d850513b04_s12 pv_449918d850513b04_t30;
typedef pv_449918d850513b04_s13 pv_449918d850513b04_t31;
typedef void *pv_449918d850513b04_t49;
typedef void *pv_449918d850513b04_t77;
typedef pv_449918d850513b04_s32 pv_449918d850513b04_t85;
typedef pv_449918d850513b04_s34 pv_449918d850513b04_t87;
typedef pv_449918d850513b04_s35 pv_449918d850513b04_t88;
typedef pv_449918d850513b04_s36 pv_449918d850513b04_t89;
typedef pv_449918d850513b04_s37 pv_449918d850513b04_t90;
struct pv_449918d850513b04_s0 {
  pv_449918d850513b04_t1 ok;
  size_t user;
  pv_449918d850513b04_t9 tag;
};
struct pv_449918d850513b04_s2 {
  pv_449918d850513b04_t4 kind;
  pv_449918d850513b04_t9 number;
};
struct pv_449918d850513b04_s3 {
  pv_449918d850513b04_t1 fits;
  size_t len;
  pv_449918d850513b04_t9 value;
};
struct pv_449918d850513b04_s4 {
  pv_449918d850513b04_t1 whole;
  pv_449918d850513b04_t4 kind;
  pv_449918d850513b04_t0 checksum;
  size_t end;
};
struct pv_449918d850513b04_s7 {
  pv_449918d850513b04_t4 how;
  pv_449918d850513b04_t0 found;
};
struct pv_449918d850513b04_s8 {
  pv_449918d850513b04_t1 ok;
  size_t start;
  pv_449918d850513b04_t0 len;
};
struct pv_449918d850513b04_s9 {
  pv_449918d850513b04_t1 ok;
  pv_449918d850513b04_t0 restarts;
  pv_449918d850513b04_t0 count;
};
struct pv_449918d850513b04_s11 {
  size_t len;
  pv_449918d850513b04_t0 value;
};
struct pv_449918d850513b04_s12 {
  pv_449918d850513b04_t1 ok;
  pv_449918d850513b04_t0 shared;
  size_t key;
  pv_449918d850513b04_t0 key_len;
  pv_449918d850513b04_t0 value_len;
};
struct pv_449918d850513b04_s13 {
  pv_449918d850513b04_t1 more;
  pv_449918d850513b04_t30 entry;
  pv_449918d850513b04_t0 restart;
};
struct pv_449918d850513b04_s32 {
  size_t offsets;
  size_t count;
  pv_449918d850513b04_t4 base_lg;
};
struct pv_449918d850513b04_s34 {
  pv_449918d850513b04_t1 ask;
  pv_449918d850513b04_t1 present;
  size_t start;
  size_t len;
};
struct pv_449918d850513b04_s35 {
  pv_449918d850513b04_t1 ok;
  size_t len;
  pv_449918d850513b04_t9 offset;
  pv_449918d850513b04_t9 size;
};
struct pv_449918d850513b04_s36 {
  size_t len;
  pv_449918d850513b04_t9 value;
};
struct pv_449918d850513b04_s37 {
  pv_449918d850513b04_t1 ok;
  size_t len;
};
struct log_sink;
struct batch_handler;
struct BlockBuilder;
#ifndef PROVERB_Slice_u8
#define PROVERB_Slice_u8
typedef struct Slice_u8 { const uint8_t *ptr; size_t len; } Slice_u8;
#endif
struct FilterBlockBuilder;
struct filter_policy;
struct cxx_string;
/* Nothing checks a call from C. The comment above a function says what its
 * caller promises. Every caller also promises that:
 * - this holds against every thread, and what another thread did to the
 *   arguments before the call is complete and visible;
 * - a call stays on one thread until it returns, is not made from a signal
 *   handler, and its thread is not cancelled before that;
 * - the library stays loaded while one of its functions or threads runs, and
 *   until each thread that called it has ended;
 * - after `fork`, the child calls no function of this library before it runs
 *   another program.
 */
#ifdef __cplusplus
extern "C" {
#endif
/* The caller promises:
 * - `key` points to as many valid values as its length says; nothing writes to it during the call.
 */
InternalParts dbformat_split(const uint8_t *key, size_t key_len);
int32_t dbformat_newer_first(uint64_t a, uint64_t b);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
FileName file_name_parse(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
LogPiece log_piece(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `to` points to a live object; nothing else but its own library reads or writes it during the call.
 * - `record` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
size_t log_add_record(struct log_sink *to, size_t at, const uint8_t *record, size_t record_len);
/* The caller promises:
 * - `all` points to as many valid values as its length says; nothing writes to it during the call.
 * - `h` points to a live object; nothing else but its own library reads or writes it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
BatchEnd write_batch_iterate(const uint8_t *all, size_t all_len, struct batch_handler *h);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
BlockShape block_shape(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
uint32_t block_restart(const uint8_t *s, size_t s_len, uint32_t restarts, uint32_t i);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
BlockEntry block_restart_entry(const uint8_t *s, size_t s_len, uint32_t restarts, uint32_t i);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
BlockStep block_next(const uint8_t *s, size_t s_len, uint32_t restarts, uint32_t count, uint32_t restart, uint32_t at, size_t key_len);
/* The caller promises:
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
struct BlockBuilder *block_builder_new(size_t interval);
/* The caller promises:
 * - `b` was given out by this library and not given back since; the caller does not use it afterwards.
 */
void block_builder_free(struct BlockBuilder *b);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
void block_builder_reset(struct BlockBuilder *b);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - `key` points to as many valid values as its length says; nothing writes to it during the call.
 * - `value` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
void block_builder_add(struct BlockBuilder *b, const uint8_t *key, size_t key_len, const uint8_t *value, size_t value_len);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing writes to it during the call.
 */
size_t block_builder_size(const struct BlockBuilder *b);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing writes to it during the call.
 */
bool block_builder_is_empty(const struct BlockBuilder *b);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - What is said above of the call holds for as long as the result is used.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
Slice_u8 block_builder_finish(struct BlockBuilder *b);
/* The caller promises:
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
struct FilterBlockBuilder *filter_builder_new(void);
/* The caller promises:
 * - `b` was given out by this library and not given back since; the caller does not use it afterwards.
 */
void filter_builder_free(struct FilterBlockBuilder *b);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - `policy` points to a live object; nothing but its own library writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
void filter_builder_start_block(struct FilterBlockBuilder *b, const struct filter_policy *policy, uint64_t block_offset);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - `key` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
void filter_builder_add(struct FilterBlockBuilder *b, const uint8_t *key, size_t key_len);
/* The caller promises:
 * - `b` points to a live object that this library gave out; nothing else reads or writes it during the call.
 * - `policy` points to a live object; nothing but its own library writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - What is said above of the call holds for as long as the result is used.
 * - Memory may be allocated and freed during the call.
 * - The program may be ended during the call.
 */
const struct cxx_string *filter_builder_finish(struct FilterBlockBuilder *b, const struct filter_policy *policy);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
FilterShape filter_block_shape(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
FilterRange filter_block_find(const uint8_t *s, size_t s_len, FilterShape shape, uint64_t block_offset);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
Handle format_get_handle(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
bool format_is_footer(const uint8_t *s, size_t s_len);
ReadLength format_read_length(uint64_t size);
/* The caller promises:
 * - `filter` points to as many valid values as its length says; nothing else reads or writes it during the call.
 * - `key` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 */
void bloom_add(uint8_t *filter, size_t filter_len, uint32_t probes, const uint8_t *key, size_t key_len);
/* The caller promises:
 * - `filter` points to as many valid values as its length says; nothing writes to it during the call.
 * - `key` points to as many valid values as its length says; nothing writes to it during the call.
 */
bool bloom_match(const uint8_t *filter, size_t filter_len, const uint8_t *key, size_t key_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
Varint32 coding_get_varint32(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
Varint64 coding_get_varint64(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `dst` points to as many valid values as its length says; nothing else reads or writes it during the call.
 */
size_t coding_put_varint(uint8_t *dst, size_t dst_len, uint64_t v);
size_t coding_varint_length(uint64_t v);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
Prefixed coding_get_prefixed(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `start` points to as many valid values as its length says; nothing else reads or writes it during the call.
 * - `limit` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 */
size_t comparator_shorten(uint8_t *start, size_t start_len, const uint8_t *limit, size_t limit_len);
/* The caller promises:
 * - `key` points to as many valid values as its length says; nothing else reads or writes it during the call.
 */
size_t comparator_successor(uint8_t *key, size_t key_len);
/* The caller promises:
 * - `t` points to as many valid values as its length says; nothing writes to it during the call.
 * - `data` points to as many valid values as its length says; nothing writes to it during the call.
 */
uint32_t crc32c_extend(const uint32_t *t, size_t t_len, uint32_t crc, const uint8_t *data, size_t data_len);
/* The caller promises:
 * - `data` points to as many valid values as its length says; nothing writes to it during the call.
 */
uint32_t hash_bytes(const uint8_t *data, size_t data_len, uint32_t seed);
/* The caller promises:
 * - `dst` points to as many valid values as its length says; nothing else reads or writes it during the call.
 */
size_t logging_put_decimal(uint8_t *dst, size_t dst_len, uint64_t num);
/* The caller promises:
 * - `s` points to as many valid values as its length says; nothing writes to it during the call.
 */
Decimal logging_get_decimal(const uint8_t *s, size_t s_len);
/* The caller promises:
 * - `dst` points to as many valid values as its length says; nothing else reads or writes it during the call.
 * - `src` points to as many valid values as its length says; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 */
size_t logging_escape(uint8_t *dst, size_t dst_len, const uint8_t *src, size_t src_len);
#ifdef __cplusplus
}
#endif
#endif

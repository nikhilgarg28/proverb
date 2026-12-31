/* Calls LevelDB's Proverb functions with the values of LevelDB's own tests
 * and with many made ones, and prints what they return. Built once with the
 * C backend's usual output and once with the readable one, both must print
 * the same. */
#include "leveldb.h"
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

static uint32_t table[1280];
static uint64_t state = 88172645463325252u;
static uint64_t next(void) {
    state ^= state << 13, state ^= state >> 7, state ^= state << 17;
    return state;
}
static uint64_t sum = 14695981039346656037u;
static void put(const void *p, size_t n) {
    for (size_t i = 0; i < n; i++) sum = (sum ^ ((const uint8_t *)p)[i]) * 1099511628211u;
}
#define PUT(x) do { __typeof__(x) x_ = (x); put(&x_, sizeof x_); } while (0)
static int bad;
static void expect(const char *what, int ok) {
    if (!ok) printf("wrong: %s\n", what), bad = 1;
}

int main(void) {
    for (uint32_t b = 0; b < 256; b++) {
        uint32_t c = b;
        for (int i = 0; i < 8; i++) c = c & 1 ? (c >> 1) ^ 0x82f63b78 : c >> 1;
        table[b] = c;
    }
    for (int j = 0; j < 4; j++)
        for (uint32_t b = 0; b < 256; b++) {
            uint32_t c = b << (8 * (3 - j));
            for (int i = 0; i < 16; i++) c = table[c & 255] ^ (c >> 8);
            table[256 + j * 256 + b] = c;
        }
    uint8_t buf[600] = {0};
    expect("crc of zeros", crc32c_extend(table, 1280, 0, buf, 32) == 0x8a9136aa);
    memset(buf, 0xff, 32);
    expect("crc of ones", crc32c_extend(table, 1280, 0, buf, 32) == 0x62a8ab43);
    for (int i = 0; i < 32; i++) buf[i] = i;
    expect("crc of a run", crc32c_extend(table, 1280, 0, buf, 32) == 0x46dd794e);
    expect("hash", hash_bytes((const uint8_t *)"\xe1\x80\xb9\x32", 4, 0xbc9f1d34) == 0xed21633a);

    /* random and nearly right input for every function */
    for (int round = 0; round < 200000; round++) {
        uint8_t in[64], out[300];
        size_t n = next() % 64, few = next() % 12;
        int small = next() % 3;
        for (size_t i = 0; i < sizeof in; i++) in[i] = small == 0 ? next() : small == 1 ? next() % 4 : '0' + next() % 10;
        uint64_t v = next() >> (next() % 64);
        uint32_t a = next() % 70, c = next() % 6, d = next() % 70;
        InternalParts parts = dbformat_split(in, n);
        PUT(parts.ok); PUT(parts.user); PUT(parts.tag);
        PUT(dbformat_newer_first(v, next() % 3 ? v : next()));
        static const char *const names[] = {"CURRENT", "LOCK", "LOG", "LOG.old", "MANIFEST-000007", "000123.log", "42.sst", "7.ldb", "9.dbtmp", "MANIFEST-", "x.log"};
        char name[40];
        snprintf(name, sizeof name, "%s%s", names[next() % 11], next() % 5 ? "" : "3");
        FileName f = file_name_parse((const uint8_t *)name, strlen(name));
        PUT(f.kind); PUT(f.number);
        LogPiece piece = log_piece(in, n);
        PUT(piece.whole); PUT(piece.kind); PUT(piece.checksum); PUT(piece.end);
        Handle h = format_get_handle(in, n);
        PUT(h.ok); PUT(h.len); PUT(h.offset); PUT(h.size);
        PUT(format_is_footer(in, n));
        ReadLength r = format_read_length(v);
        PUT(r.ok); PUT(r.len);
        Varint32 x = coding_get_varint32(in, few);
        PUT(x.len); PUT(x.value);
        Varint64 y = coding_get_varint64(in, few);
        PUT(y.len); PUT(y.value);
        Prefixed z = coding_get_prefixed(in, n);
        PUT(z.ok); PUT(z.start); PUT(z.len);
        memset(out, 0, sizeof out);
        size_t len = coding_put_varint(out, 20, v);
        PUT(len); put(out, 20);
        PUT(coding_varint_length(v));
        expect("a varint read back", coding_get_varint64(out, len).value == v && coding_get_varint64(out, len).len == len);
        memset(out, 0, sizeof out);
        size_t at = logging_put_decimal(out, 20, v);
        PUT(at); put(out, 20);
        Decimal back = logging_get_decimal(out + at, 20 - at);
        expect("a number read back", back.fits && back.value == v && back.len == 20 - at);
        Decimal number = logging_get_decimal(in, n);
        PUT(number.fits); PUT(number.len); PUT(number.value);
        memset(out, 0, sizeof out);
        PUT(logging_escape(out, 256, in, n)); put(out, sizeof out);
        memcpy(out, in, sizeof in);
        PUT(comparator_shorten(out, few, in + 20, n % 20)); put(out, sizeof in);
        memcpy(out, in, sizeof in);
        memset(out, 255, few / 2);
        PUT(comparator_successor(out, few)); put(out, sizeof in);
        PUT(crc32c_extend(table, 1280, (uint32_t)v, in, n));
        PUT(hash_bytes(in, n, (uint32_t)v));
        memcpy(out, in, sizeof in);
        bloom_add(out, n + 1, 1 + few, in, few); put(out, sizeof in);
        out[n + 1] = 1 + few;
        PUT(bloom_match(out, n + 2, in, few));
        PUT(bloom_match(in, n, in + 3, few));
        BlockShape shape = block_shape(in, n);
        PUT(shape.ok); PUT(shape.restarts); PUT(shape.count);
        PUT(block_restart(in, n, a, c));
        BlockEntry e = block_restart_entry(in, n, a, c);
        PUT(e.ok); PUT(e.shared); PUT(e.key); PUT(e.key_len); PUT(e.value_len);
        BlockStep step = block_next(in, n, a, c, next() % 6, d, few);
        PUT(step.more); PUT(step.entry.ok); PUT(step.entry.key); PUT(step.entry.key_len); PUT(step.restart);
        if (round % 50) continue;
        /* a whole block, read back entry by entry */
        struct BlockBuilder *b = block_builder_new(1 + few);
        for (int again = 0; again < 2; again++) {
            uint8_t key[8] = {0};
            uint32_t entries = next() % 40;
            for (uint32_t i = 0; i < entries; i++) {
                key[2] = i / 4, key[3] = i % 4 * 9;
                block_builder_add(b, key, 4 + i % 3, in, next() % 64);
            }
            PUT(block_builder_is_empty(b));
            size_t size = block_builder_size(b);
            Slice_u8 whole = block_builder_finish(b);
            expect("the size said before", size == whole.len);
            put(whole.ptr, whole.len);
            BlockShape s = block_shape(whole.ptr, whole.len);
            expect("a block's shape", s.ok);
            uint32_t where = 0, restart = 0, seen = 0;
            size_t key_len = 0;
            for (;;) {
                BlockStep t = block_next(whole.ptr, whole.len, s.restarts, s.count, restart, where, key_len);
                PUT(t.more); PUT(t.entry.ok); PUT(t.entry.key); PUT(t.restart);
                if (!t.more || !t.entry.ok) break;
                key_len = t.entry.shared + t.entry.key_len;
                where = t.entry.key + t.entry.key_len + t.entry.value_len;
                restart = t.restart;
                seen++;
            }
            expect("every entry of a block", seen == entries);
            block_builder_reset(b);
        }
        block_builder_free(b);
    }

    struct BlockBuilder *b = block_builder_new(16);
    block_builder_add(b, (const uint8_t *)"apple", 5, (const uint8_t *)"1", 1);
    block_builder_add(b, (const uint8_t *)"apply", 5, (const uint8_t *)"22", 2);
    expect("size of a block", block_builder_size(b) == 23);
    block_builder_free(b);
    printf("%s, sum %016llx\n", bad ? "wrong" : "right", (unsigned long long)sum);
    return bad;
}

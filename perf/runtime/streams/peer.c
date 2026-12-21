// Public libdeflate API. Also works with the versioned runtime-only library.
#include <stddef.h>
#include <stdint.h>
#include <string.h>
struct libdeflate_compressor;
struct libdeflate_decompressor;
struct libdeflate_compressor *libdeflate_alloc_compressor(int);
struct libdeflate_decompressor *libdeflate_alloc_decompressor(void);
void libdeflate_free_compressor(struct libdeflate_compressor *);
void libdeflate_free_decompressor(struct libdeflate_decompressor *);
size_t libdeflate_deflate_compress(struct libdeflate_compressor *, const void *,
                                   size_t, void *, size_t);
int libdeflate_deflate_decompress(struct libdeflate_decompressor *, const void *,
                                  size_t, void *, size_t, size_t *);

size_t libdeflate_zlib_compress(struct libdeflate_compressor *, const void *,
                                   size_t, void *, size_t);
int libdeflate_zlib_decompress(struct libdeflate_decompressor *, const void *,
                                  size_t, void *, size_t, size_t *);

uint32_t peer(const uint8_t *x, uint8_t *y, uint32_t n, uint32_t limit,
              uint32_t encode) {
    size_t size = 0;
    if (encode & 1) {
        struct libdeflate_compressor *c = libdeflate_alloc_compressor(1);
        if (!c) return UINT32_MAX;
        size = (encode & 8 ? libdeflate_zlib_compress : libdeflate_deflate_compress)(
            c, x, n, y, limit);
        libdeflate_free_compressor(c);
        return size ? (uint32_t)size : UINT32_MAX;
    }
    struct libdeflate_decompressor *d = libdeflate_alloc_decompressor();
    if (!d) return UINT32_MAX;
    int status = (encode & 8 ? libdeflate_zlib_decompress : libdeflate_deflate_decompress)(
        d, x, n, y, limit, &size);
    libdeflate_free_decompressor(d);
    return status ? UINT32_MAX : (uint32_t)size;
}


static uint32_t insert(uint64_t *slots, uint32_t size, uint32_t key, uint32_t add) {
    uint32_t mask = size - 1;
    uint32_t i = key * 2654435761u & mask;
    for (;;) {
        uint64_t old = slots[size + i];
        if (!old || old >> 32 == key) {
            uint32_t count = (uint32_t)old + add;
            slots[size + i] = ((uint64_t)key << 32) | count;
            return count;
        }
        i = (i + 1) & mask;
    }
}

// Benchmark target is little-endian x86-64.
uint32_t counts(const uint8_t *x, uint8_t *y, uint32_t n, uint32_t limit,
                uint32_t mode) {
    if (n > limit || n % 4 || mode) return UINT32_MAX;
    uint64_t slots[262144] = {0};
    uint32_t size = 1024, used = 0;
    for (uint32_t i = 0; i < n; i += 4) {
        uint32_t key;
        memcpy(&key, x+i, 4);
        uint32_t count = insert(slots, size, key, 1);
        if (count == 1) {
            if (++used > 65536) return UINT32_MAX;
            if (used == size / 2 && size < 131072) {
                for (uint32_t j = size; j < 2*size; ++j) {
                    uint64_t old = slots[j];
                    if (old) insert(slots, 2*size, old >> 32, (uint32_t)old);
                }
                size *= 2;
            }
        }
        memcpy(y+i, &count, 4);
    }
    return n;
}

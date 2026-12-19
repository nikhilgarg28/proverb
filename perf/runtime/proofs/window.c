#include <stddef.h>
#include <stdint.h>

static size_t circular_slot(size_t i, size_t len) {
    return len ? i % len : 0;
}

static uint32_t scan(const uint32_t *xs, size_t len, uint32_t seed) {
    size_t slot = 0;
    uint32_t total = 0;
    for (size_t i = 0; i < len; i++) {
        total += xs[slot] ^ (uint32_t)circular_slot(slot, len);
        seed = seed * 1664525u + 1013904223u;
        if (seed < 2147483648u) slot++;
    }
    return total;
}

uint32_t bench(uint32_t n) {
    uint32_t xs[1024] = {0};
    size_t len = n & 1023;
    for (size_t i = 0; i < len; i++) xs[i] = (uint32_t)i * n;
    return scan(xs, len, n);
}

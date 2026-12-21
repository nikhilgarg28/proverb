// One in-place partition around the midpoint, then an order-sensitive checksum.
#include <stdint.h>

uint32_t bench(uint32_t n) {
    uint32_t data[8192], seed = n, mode = n >> 24;
    for (uint32_t i = 0; i < 8192; ++i) {
        seed = seed * 22695477 + 1;
        uint32_t x = seed >> 19;
        if (mode == 1) x = i;
        if (mode == 2 && (seed & 3)) x = 4096;
        data[i] = x;
    }
    uint32_t slot = 0;
    for (uint32_t i = 0; i < 8192; ++i) {
        uint32_t x = data[i];
        if (x < 4096) {
            data[i] = data[slot];
            data[slot++] = x;
        }
    }
    uint32_t sum = slot;
    for (uint32_t i = 0; i < 8192; ++i) sum += data[i] * i;
    return sum;
}

#include <stdint.h>
#include <string.h>

uint32_t bench(uint32_t seed) {
    uint8_t bins[4096];
    memset(bins, (uint8_t)seed, sizeof bins);
    for (unsigned i = 0; i < 1024; i++) {
        seed = seed * 1664525u + 1013904223u;
        bins[seed >> 20]++;
    }
    uint32_t sum = 0;
    for (unsigned i = 0; i < 4096; i++) sum += bins[i];
    return sum;
}

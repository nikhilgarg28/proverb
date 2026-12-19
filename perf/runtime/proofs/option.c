#include <stdint.h>

// The cursor advances at most once per iteration and stays below 256.
// Give C the direct loop without an optional value or a failure branch.
uint32_t bench(uint32_t seed) {
    uint32_t slot = 0, total = 0;
    for (unsigned i = 0; i < 256; i++) {
        total += slot;
        seed = seed * 1664525u + 1013904223u;
        if (seed < 2147483648u) slot++;
    }
    return total;
}

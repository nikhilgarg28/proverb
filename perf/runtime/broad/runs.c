#include <stdint.h>

static uint32_t length(uint32_t x) {
    uint32_t count = 0;
    while (x > 1) {
        uint32_t odd = x % 2;
        uint32_t base = odd ? x : 0;
        if (base > 1431655764) return UINT32_MAX;
        uint32_t triple = 3 * base + 1;
        if (odd) x = triple;
        x >>= 1;
        if (count > UINT32_MAX - 1 - odd) return UINT32_MAX;
        count += 1 + odd;
    }
    return count;
}

uint32_t bench(uint32_t n) {
    if (n > 100000) return UINT32_MAX;
    uint32_t total = 0;
    for (uint32_t i = 2; i <= n; ++i) {
        uint32_t steps = length(i);
        if (total > UINT32_MAX - steps) return UINT32_MAX;
        total += steps;
    }
    return total;
}

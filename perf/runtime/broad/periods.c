#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n > 16384) return UINT32_MAX;
    uint32_t due[16384] = {0};
    for (uint32_t step = n + 1; step <= n + 64; ++step)
        for (uint32_t j = step; j < 16384; j += step) due[j] = 1;
    uint32_t count = 0;
    for (unsigned i = 0; i < 16384; ++i) count += due[i];
    return count;
}

#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n > 32768) return UINT32_MAX;
    uint32_t samples[32768] = {0};
    for (uint32_t step = 101; step <= n; ++step)
        for (uint32_t j = step; j < 32768; j += step)
            samples[j] = 1;
    uint32_t count = 0;
    for (unsigned i = 0; i < 32768; ++i) count += samples[i];
    return count;
}

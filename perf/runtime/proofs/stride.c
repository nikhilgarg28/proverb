#include <stdint.h>

uint32_t bench(uint32_t n) {
    uint32_t samples[32768] = {0};
    uint32_t step = n % 256 + 1;
    for (uint32_t j = n >> 24; j < 32768; j += step) samples[j] = 1;
    uint32_t count = 0;
    for (unsigned i = 0; i < 32768; ++i) count += samples[i];
    return count;
}

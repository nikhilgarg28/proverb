#include <stdint.h>

uint32_t bench(uint32_t seed) {
    uint32_t cost[128] = {0};
    for (unsigned i = 1; i < 128; ++i) cost[i] = UINT32_MAX;
    for (unsigned y = 0; y < 128; ++y) {
        uint32_t left = UINT32_MAX;
        for (unsigned x = 0; x < 128; ++x) {
            seed = seed * 1664525 + 1013904223;
            if (cost[x] < left) left = cost[x];
            left += seed >> 24;
            cost[x] = left;
        }
    }
    return cost[127];
}

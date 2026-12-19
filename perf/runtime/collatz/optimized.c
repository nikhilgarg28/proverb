#include <stdint.h>
#include <stdlib.h>

uint32_t bench(uint32_t n) {
    if (n > 100000) abort();
    if (n < 2) return 0;
    uint32_t cache[100001] = {0};
    uint32_t total = 0;
    for (uint32_t start = 2; start <= n; ++start) {
        uint32_t x = start, steps = 0;
        while (x >= start) {
            if ((x & 1) == 0) {
                x >>= 1;
                ++steps;
            } else {
                x += (x >> 1) + 1;
                steps += 2;
            }
        }
        cache[start] = steps + cache[x];
        total += cache[start];
    }
    return total;
}

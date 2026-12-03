#include <stdint.h>
#include <stdlib.h>
uint32_t bench(uint32_t n) {
    if (n > 100000) abort();
    if (n < 2) return 0;
    uint32_t *cache = malloc(((size_t)n + 1) * sizeof(*cache));
    if (!cache) abort();
    cache[1] = 0;
    uint32_t total = 0;
    for (uint32_t start = 2; start <= n; ++start) {
        uint32_t x = start, steps = 0;
        while (x >= start) {
            if (x % 2 == 0) { x /= 2; ++steps; }
            else { x = x + x / 2 + 1; steps += 2; }
        }
        cache[start] = steps + cache[x];
        total += cache[start];
    }
    free(cache);
    return total;
}

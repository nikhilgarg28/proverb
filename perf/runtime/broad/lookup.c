// Lower bound with random, ascending or repeated queries.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t table[4096], total = 0, seed = n, mode = n >> 24;
    for (uint32_t i = 0; i < 4096; ++i) table[i] = i * (n % 3 + 2);
    for (uint32_t i = 0; i < 8192; ++i) {
        seed = seed * 1664525 + 1013904223;
        uint32_t key = seed >> 18;
        if (mode == 1) key = i * 2;
        if (mode == 2) key = n % 8192;
        size_t left = 0, right = 4096;
        while (left < right) {
            size_t mid = (left + right) >> 1;
            if (table[mid] < key) left = mid + 1;
            else right = mid;
        }
        total += left;
    }
    return total;
}

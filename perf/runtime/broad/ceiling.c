// Upper bound with random, ascending or repeated queries.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t table[2048], total = 0, seed = n, mode = n >> 24;
    for (uint32_t i = 0; i < 2048; ++i) table[i] = i * (n % 3 + 2);
    for (uint32_t i = 0; i < 4096; ++i) {
        seed = seed * 1664525 + 1013904223;
        uint32_t key = seed >> 19;
        if (mode == 1) key = i * 2;
        if (mode == 2) key = n % 4096;
        size_t left = 0, right = 2048;
        while (left < right) {
            size_t mid = left + ((right - left) >> 1);
            if (key < table[mid]) right = mid;
            else left = mid + 1;
        }
        total += left;
    }
    return total;
}

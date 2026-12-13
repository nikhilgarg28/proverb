#include <stddef.h>
#include <stdint.h>

uint32_t bench(uint32_t n) {
    uint32_t a[1024] = {0};
    uint32_t b[1024] = {0};
    uint32_t seed = n;
    size_t i = 0;
    while (i < 1024) {
        seed = (seed * 1664525) + (1013904223);
        a[i] = seed >> 16;
        seed = (seed * 1664525) + (1013904223);
        b[i] = seed >> 16;
        i = i + 1;
    }
    uint32_t c[1024] = {0};
    i = 0;
    while (i < 31) {
        size_t k = 0;
        while (k < 32) {
            uint32_t x = a[i * 32 + k];
            uint32_t y = a[(i + 1) * 32 + k];
            size_t j = 0;
            while (j < 32) {
                size_t idx = i * 32 + j;
                uint32_t v = b[k * 32 + j];
                c[idx] += x * v;
                c[idx + 32] += y * v;
                j = j + 1;
            }
            k = k + 1;
        }
        i = i + 2;
    }
    uint32_t total = 0u;
    i = 0;
    while (i < 1024) {
        total = (total * 31) + (c[i]);
        i = i + 1;
    }
    return total;
}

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
    uint32_t s0 = 0u;
    uint32_t s1 = 0u;
    i = 0;
    while (i < 1023) {
        uint32_t v0 = (a[i + 0] * b[i + 0]);
        s0 = (s0 + v0);
        uint32_t v1 = (a[i + 1] * b[i + 1]);
        s1 = (s1 + v1);
        i = i + 2;
    }
    uint32_t sum = (s0 + s1);
    return sum;
}

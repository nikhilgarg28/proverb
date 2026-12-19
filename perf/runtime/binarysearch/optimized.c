#include <stddef.h>
#include <stdint.h>

uint32_t bench(uint32_t n) {
    uint32_t a[1024] = {0};
    size_t i = 0;
    while (i < 1024) {
        a[i] = (i) * (3);
        i = i + 1;
    }
    uint32_t total = 0u;
    uint32_t seed = n;
    i = 0;
    while (i < 512) {
        seed = (seed * 1664525) + (1013904223);
        uint32_t key = seed >> 20;
        size_t left = 0;
        size_t step = 1024;
        while (step > 0) {
            size_t next = (left + step);
            if (next > 0) {
                if (next <= 1024) {
                    if (a[next - 1] < key) {
                        left = next;
                    }
                }
            }
            step = step >> 1;
        }
        total = (total + left);
        i = i + 1;
    }
    return total;
}

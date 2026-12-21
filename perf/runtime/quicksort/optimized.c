#include <stddef.h>
#include <stdint.h>

static void sort(uint32_t *a, size_t lo, size_t hi) {
    if (hi <= 512) {
        if (lo < hi) {
            if (hi - lo <= 12) {
                size_t pos = lo;
                while (pos < hi) {
                    size_t j = pos;
                    while (j > lo) {
                        if (j < 512) {
                            uint32_t x = a[j];
                            uint32_t y = a[j - 1];
                            if (x >= y) {
                                break;
                            }
                            a[j] = y;
                            a[j - 1] = x;
                        }
                        j = j - 1;
                    }
                    pos = pos + 1;
                }
                return;
            }
            size_t end = hi - 1;
            if (lo >= end) {
                return;
            }
            uint32_t pivot = a[end];
            size_t slot = lo;
            size_t i = lo;
            while (i < end) {
                uint32_t x = a[i];
                if (x < pivot) {
                    if (slot < 512) {
                        uint32_t y = a[slot];
                        a[i] = y;
                        a[slot] = x;
                        slot = slot + 1;
                    }
                }
                i = i + 1;
            }
            if (slot < 512) {
                uint32_t y = a[slot];
                a[end] = y;
                a[slot] = pivot;
                sort(a, lo, slot);
                sort(a, slot + 1, hi);
            }
        }
    }
}
uint32_t bench(uint32_t n) {
    uint32_t a[512] = {0};
    uint32_t seed = n;
    size_t i = 0;
    while (i < 512) {
        seed = (seed * 1664525) + (1013904223);
        a[i] = seed >> 16;
        i = i + 1;
    }
    sort(a, 0, 512);
    uint32_t total = 0u;
    i = 0;
    while (i < 512) {
        total = (total * 31) + (a[i]);
        i = i + 1;
    }
    return total;
}

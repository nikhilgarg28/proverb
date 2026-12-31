#include <stdint.h>
#include <stdlib.h>

typedef struct { uint32_t data[1024]; } Array;

static Array make(uint32_t n) {
    Array a;
    uint32_t x = n;
    for (uint32_t i = 0; i < 1024; ++i) {
        a.data[1023 - i] = x;
        x = x * 33 + 1;
    }
    return a;
}

uint32_t bench(uint32_t n) {
    if (n > 4096) abort();
    Array a = make(n);
    uint32_t sum = 0;
    for (uint32_t i = 0; i < 1024; ++i)
        sum = sum * 31 + a.data[i];
    return sum;
}

// Eight rounds of a three-point diffusion step with fixed zero boundaries.
#include <stdint.h>
#include <stddef.h>

uint32_t bench(uint32_t n) {
    uint32_t data[4096], sum = 0;
    for (uint32_t i = 0; i < 4096; ++i) {
        uint32_t x = i * n;
        data[i] = (x ^ (x >> 13)) >> 24;
    }
    uint32_t scratch[4096] = {0};
    data[0] = data[4095] = 0;
    for (int pass = 0; pass < 8; ++pass) {
        for (int i = 1; i < 4095; ++i)
            scratch[i] = (data[i-1] + 2*data[i] + data[i+1]) >> 2;
        for (int i = 1; i < 4095; ++i)
            data[i] = (scratch[i-1] + 2*scratch[i] + scratch[i+1]) >> 2;
    }
    for (int i = 0; i < 4096; ++i) sum += data[i];
    return sum;
}

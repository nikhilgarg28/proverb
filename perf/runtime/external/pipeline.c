// Direct one-pass implementations. Unsigned arithmetic wraps modulo 2^32.
#include <stdint.h>
#include <stddef.h>

#if defined(contrast)
static inline uint32_t sample(uint32_t v) {
    return ((v ^ (v >> 15)) * 71u) >> 17;
}
#endif

uint32_t bench(const uint32_t x[static N]) {
    uint32_t sum = 0;
#if defined(moments)
    uint32_t squares = 0;
    for (size_t i = 0; i < N; ++i) {
        uint32_t v = x[i] & 4095;
        sum += v;
        squares += v * v;
    }
    return squares + (sum >> 3);
#elif defined(framing)
    for (size_t i = 0; i < N; ++i)
        if (x[i] >> 16 == 65535) return i;
    return N;
#elif defined(drawdown)
    uint32_t peak = 0;
    for (size_t i = 0; i < N; ++i) {
        uint32_t price = x[i] >> 8;
        if (price > peak) peak = price;
        if (peak - price > sum) sum = peak - price;
    }
#elif defined(words)
    uint32_t previous = 0;
    for (size_t i = 0; i < N; ++i) {
        uint32_t b = x[i] & 255;
        sum += (previous <= 32) & (b > 32);
        previous = b;
    }
#elif defined(routes)
    for (size_t i = 0; i < N; ++i) sum = x[sum & 16383];
#elif defined(frequency)
    uint32_t bins[64] = {0};
    for (size_t i = 0; i < N; ++i) ++bins[x[i] >> 26];
    for (size_t j = 0; j < 64; ++j) sum += bins[j] * bins[j];
#elif defined(lag)
    sum = 17;
    for (size_t i = 29; i < N; ++i) sum += (x[i-29] ^ x[i]) >> 19;
#elif defined(contrast)
    for (size_t i = 5; i < N; ++i)
        sum += (sample(x[i-5]) ^ sample(x[i-3])) | sample(x[i]);
#elif defined(correlation)
    sum = 31;
    for (size_t i = 7; i < N; ++i) sum += (x[i-7] & 4095) * (x[i] & 4095);
#elif defined(scale)
    sum = 7;
    for (size_t i = 2; i < N; ++i)
        sum += ((x[i-2] >> 8) * 17 + 29) ^ ((x[i] >> 8) * 17 + 29);
#elif defined(slope)
    sum = 1;
    for (size_t i = 1; i < N; ++i) sum = sum * 33 ^ ((x[i-1] >> 16) - (x[i] >> 16));
#elif defined(delta)
    sum = 9;
    for (size_t i = 1; i < N; ++i) sum += ((x[i-1] >> 20) * 37) ^ ((x[i] >> 20) * 37);
#elif defined(echo)
    sum = 17;
    for (size_t i = 0; i < 1500; ++i) sum = sum * 31 ^ ((x[i] * 73 >> 7) * (x[i+2] * 73 >> 7));
#else
#if defined(weighted)
    sum = 109;
#elif defined(sparse)
    sum = x[2];
#elif defined(table)
    sum = x[0];
#elif defined(layers)
    sum = 17;
#elif defined(feedback)
    sum = 1;
#endif
    for (size_t i = 0; i < N; ++i) {
        uint32_t a = x[i];
#if defined(chain)
        sum += (a >> 16) * 13;
#elif defined(fields)
        sum += (a >> 16) ^ (a & 65535);
#elif defined(small)
        sum += (a >> 23) * (a & 511);
#elif defined(bias)
        sum += a ^ ((x[0] >> 16) * 13);
#elif defined(filled)
        sum += x[a & 4095] * 13;
#elif defined(layers)
        sum += ((a >> 15) * 37) ^ (a >> 15);
#elif defined(combination)
        sum += ((a >> 16) + (a & 65535)) ^ x[5] ^ x[17];
#elif defined(weighted)
        sum += (a & 65535) * 65537;
#elif defined(lookup)
        sum += x[a >> 19] >> 11;
#elif defined(table)
        sum += x[a & 2047] >> 11;
#elif defined(sparse)
        if ((a & 4095) < N) sum += x[a & 4095] * 127;
#elif defined(energy)
        sum += (a & 1023) * (a & 1023);
#elif defined(feedback)
        sum = sum * 33 ^ (a * 37 >> 11);
#elif defined(gate)
        uint32_t y = (a ^ (a >> 13)) * 31;
        if (y > 2600000000u) sum += y;
#elif defined(calibration)
        uint32_t y = 1000000 - (a >> 16) * 13;
        if (y < 550000) sum += y;
#else
#error unknown kernel
#endif
    }
#endif
    return sum;
}

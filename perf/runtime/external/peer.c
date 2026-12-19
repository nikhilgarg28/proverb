#include <stdint.h>
#if defined(distance) || defined(product)
typedef uint8_t sample;
#else
typedef uint32_t sample;
#endif

static inline uint32_t project(sample x) {
#if defined(distance) || defined(product)
    return x;
#elif defined(low)
    return x & 255;
#elif defined(wide)
    return x >> 23;
#else
    return x >> 24;
#endif
}

#ifdef adjacent
uint32_t bench(const sample *x) {
    uint32_t data[8192];
    for (int i = 0; i < 8192; ++i) data[i] = project(x[i]);
    uint32_t sum = 0;
    for (int i = 0; i < 8191; ++i) {
        uint32_t a = data[i], b = data[i + 1];
#else
uint32_t bench(const sample *x, const sample *y) {
    uint32_t sum = 0;
    for (int i = 0; i < 8192; ++i) {
        uint32_t a = project(x[i]), b = project(y[i]);
#endif
#ifdef product
        sum += a * b;
#else
        sum += a >= b ? a - b : b - a;
#endif
    }
    return sum;
}

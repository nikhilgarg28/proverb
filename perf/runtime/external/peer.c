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

#if defined(crest) || defined(taps)
uint32_t bench(const sample *x) {
    uint32_t sum = 0;
#ifdef crest
    for (int i = 0; i < 8190; ++i) {
        uint32_t b = project(x[i+1]);
        sum += b > project(x[i]) && b >= project(x[i+2]);
    }
#else
    for (int i = 0; i < 8189; ++i)
        sum += (project(x[i]) + 2*project(x[i+1]) + 3*project(x[i+2]) + 2*project(x[i+3])) >> 3;
#endif
    return sum;
}
#elif defined(changes) || defined(classify)
uint32_t bench(const sample *x) {
    uint32_t sum = 0;
#ifdef changes
    for (int i = 0; i < 8191; ++i)
        sum += (x[i] < 1700000000u) != (x[i+1] < 1700000000u);
#else
    for (int i = 0; i < 8192; ++i) {
        uint32_t v = x[i];
        sum += v < 536870912u ? 17u : v < 2147483648u ? 4294967291u : v < 3758096384u ? 53u : 9u;
    }
#endif
    return sum;
}
#else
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
#endif

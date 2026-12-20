#include <stdint.h>
#if defined(spread)
#define N 4099
#define STEPS 6
#elif defined(drift)
#define N 3077
#define STEPS 4
#endif

uint32_t bench(const uint8_t *x) {
    uint32_t sum = 0;
#if defined(ridge)
    for (int i = 1; i < 8192; ++i)
        sum += x[i] > x[i-1] && x[i] >= x[i+1];
#elif defined(triad)
    for (int i = 0; i < 4112; ++i)
        sum += (2*x[i] + 3*x[i+1] + 5*x[i+2]) >> 4;
#elif defined(mix)
    for (int i = 0; i < 8192; ++i)
        sum += (x[i] + 2*x[i+1] + 3*x[i+2] + 2*x[i+3]) >> 3;
#else
    uint16_t a[N] = {0}, b[N] = {0};
    for (int i = 1; i < N-1; ++i) a[i] = x[i];
    uint16_t *src = a, *dst = b;
    for (int pass = 0; pass < STEPS; ++pass) {
        for (int i = 1; i < N-1; ++i) {
#ifdef spread
            dst[i] = (src[i-1] + 2*src[i] + src[i+1]) >> 2;
#else
            dst[i] = (src[i-1] + src[i] + 2*src[i+1]) >> 2;
#endif
        }
        uint16_t *tmp = src;
        src = dst;
        dst = tmp;
    }
    for (int i = 0; i < N; ++i) sum += src[i];
#endif
    return sum;
}

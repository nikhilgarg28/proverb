#include <stdint.h>
#include <stdlib.h>
typedef struct { uint32_t current, next; } Pair;
static Pair pair(uint32_t n) {
    if (!n) return (Pair){0, 1};
    Pair p = pair(n / 2);
    uint32_t a = p.current, b = p.next;
    uint32_t c = a * (2 * b - a), d = a * a + b * b;
    return (n & 1) ? (Pair){d, c + d} : (Pair){c, d};
}
uint32_t bench(uint32_t n) {
    if (n > 46) abort();
    return pair(n).current;
}

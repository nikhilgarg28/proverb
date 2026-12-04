#include <stdint.h>
#include <stdlib.h>
static uint32_t ack(uint32_t m, uint32_t n) {
    if (!m) return n + 1;
    if (!n) return ack(m - 1, 1);
    return ack(m - 1, ack(m, n - 1));
}
uint32_t bench(uint32_t n) {
    if (n > 12) abort();
    return ack(3, n);
}

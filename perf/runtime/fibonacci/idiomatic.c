#include <stdint.h>
#include <stdlib.h>
static uint32_t fib(uint32_t n) {
    return n < 2 ? n : fib(n - 1) + fib(n - 2);
}
uint32_t bench(uint32_t n) {
    if (n > 46) abort();
    return fib(n);
}

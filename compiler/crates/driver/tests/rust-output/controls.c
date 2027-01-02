// Test host only. Change the controls on the C side of a real ABI call.
// No Rust runs before entry or after restoration in this process.
#include "api.h"
#include <stdio.h>
#include <stdint.h>

#if defined(__x86_64__)
static uint64_t controls(void) {
    uint32_t sse;
    uint16_t x87;
    __asm__ volatile("stmxcsr %0; fnstcw %1" : "=m"(sse), "=m"(x87));
    return ((uint64_t)x87 << 32) | (sse & ~63u);
}
static void set(uint64_t value) {
    uint32_t sse = (uint32_t)value;
    uint16_t x87 = value >> 32;
    __asm__ volatile("fnclex; fldcw %0; ldmxcsr %1" :: "m"(x87), "m"(sse) : "memory");
}
#define NORMAL ((UINT64_C(0x37f) << 32) | 0x1f80)
// Different rounding directions in x87 and SSE, flush to zero, and
// divide-by-zero unmasked in both units. SSE2 is mandatory on x86-64.
#define OUTER ((UINT64_C(0xb7b) << 32) | 0xbd80)
#define INNER ((UINT64_C(0x77f) << 32) | 0x5f80)
#elif defined(__aarch64__)
static uint64_t controls(void) {
    uint64_t value;
    __asm__ volatile("mrs %0, fpcr" : "=r"(value));
    return value;
}
static void set(uint64_t value) {
    __asm__ volatile("msr fpcr, %0; isb" :: "r"(value) : "memory");
}
#define NORMAL UINT64_C(0)
// FZ, round up and enable the division trap if the CPU implements it.
// Some ARM CPUs hardwire all trap enables to zero. Read back the value.
#define OUTER UINT64_C(0x01400200)
#define INNER UINT64_C(0x00800000)
#endif

static unsigned visits;
static uint64_t (*callback)(uint64_t) = observe;

uint64_t nested(uint64_t seen, uint64_t depth) {
    ++visits;
    if (seen != NORMAL || controls() != NORMAL) return 1;
    if (depth == 0) return 0;
    set(INNER);
    uint64_t result = callback(depth - 1);
    uint64_t after = controls();
    set(NORMAL);
    return result || after != INNER;
}

int main(void) {
    uint64_t original = controls();
    set(OUTER);
    uint64_t before = controls();
    uint64_t failure = observe(1);
    uint64_t after = controls();
    uint64_t sum = eight(1, 2, 4, 8, 16, 32, 64, 128);
    uint64_t last = controls();
    set(original);
    printf("outer=%llx after=%llx last=%llx visits=%u result=%llu\n",
           (unsigned long long)before, (unsigned long long)after,
           (unsigned long long)last, visits, (unsigned long long)sum);
#if defined(__x86_64__)
    if (before != OUTER) return 2;
#else
    if ((before & ~UINT64_C(0x200)) != (OUTER & ~UINT64_C(0x200))) return 2;
#endif
    return failure || visits != 2 || after != before || last != before || sum != 383;
}

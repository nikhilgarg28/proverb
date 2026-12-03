#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
extern uint32_t bench(uint32_t);
static double seconds(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &t)) abort();
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}
int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--one") == 0) {
        printf("%" PRIu32 "\n", bench((uint32_t)strtoul(argv[2], NULL, 10)));
        return 0;
    }
    if (argc != 7) return 2;
    uint64_t rounds = strtoull(argv[1], NULL, 10);
    uint32_t n = (uint32_t)strtoul(argv[2], NULL, 10);
    if (rounds == 0 || rounds % 4 != 0 || n < 3) return 2;
    uint64_t expected = 0;
    for (unsigned j = 0; j < 4; ++j) {
        uint32_t want = (uint32_t)strtoul(argv[3 + j], NULL, 10);
        if (bench(n - j) != want) { fputs("incorrect result\n", stderr); return 3; }
        expected += want;
    }
    expected *= rounds / 4;
    uint64_t checksum = 0;
    double before = seconds();
    for (uint64_t i = 0; i < rounds; ++i) checksum += bench(n - (uint32_t)(i & 3));
    double elapsed = seconds() - before;
    if (checksum != expected) { fputs("incorrect timed checksum\n", stderr); return 4; }
    printf("{\"seconds\":%.9f,\"calls\":%" PRIu64 ",\"checksum\":%" PRIu64 "}\n", elapsed, rounds, checksum);
    return 0;
}

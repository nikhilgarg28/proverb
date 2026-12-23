// zlib's Adler-32 against the one in Proverb: the same answers on 200,000
// random inputs, and the time of one call.
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "hosted.h"
unsigned long adler32_z(unsigned long, const unsigned char *, size_t);

static unsigned char data[65536];

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e9 + t.tv_nsec;
}

int main(void) {
  for (size_t i = 0; i < sizeof data; i++) data[i] = rand();
  for (int i = 0; i < 200000; i++) {
    size_t at = rand() % 40000, n = rand() % (i < 3000 ? 20000 : 40);
    uint32_t sum = (uint32_t)(rand() % 65521) << 16 | rand() % 65521;
    if (adler32_z(sum, data + at, n) != adler32_update(sum, data + at, n)) {
      puts("adler32: the answers differ");
      return 1;
    }
  }
  puts("adler32: the same on 200,000 inputs");
  size_t sizes[] = {16, 256, 65536};
  for (int k = 0; k < 3; k++) {
    size_t n = sizes[k];
    double best[2] = {1e99, 1e99};
    volatile unsigned long sum = 1;
    for (int round = 0; round < 9; round++)
      for (int ours = 0; ours < 2; ours++) {
        long calls = 20000000 / (n + 50);
        double t = now();
        for (long i = 0; i < calls; i++)
          sum = ours ? adler32_update(sum, data, n) : adler32_z(sum, data, n);
        t = (now() - t) / calls;
        if (t < best[ours]) best[ours] = t;
      }
    printf("  %5zu bytes: zlib %.1f ns, Proverb %.1f ns\n", n, best[0], best[1]);
  }
}

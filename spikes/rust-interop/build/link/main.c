#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
uint32_t pv_regex_count(const char*, size_t);
uint32_t pv_zstd_roundtrip(size_t);
void pv_panic(void);
#ifdef WITH_B
size_t pv_b_len(size_t);
#endif
int main(int argc, char **argv) {
  const char *s = "a1 b22 c333";
  printf("regex: %u\n", pv_regex_count(s, strlen(s)));
  printf("zstd: %u\n", pv_zstd_roundtrip(100000));
#ifdef WITH_B
  printf("b: %zu\n", pv_b_len(5));
#endif
  if (argc > 1) pv_panic();
  return 0;
}

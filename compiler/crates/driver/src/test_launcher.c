#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct NumericReport {
  uint32_t failed;
  uint32_t code;
} NumericReport;

extern const size_t pv_test_count;
extern NumericReport (*const pv_test_entries[])(void);
int main(int argc, char **argv) {
  if (argc != 4 || strlen(argv[3]) != 32) return 2;
  const unsigned char *digit = (const unsigned char *)argv[1];
  if (!*digit) return 2;
  size_t index = 0;
  while (*digit) {
    unsigned int value = *digit++ - '0';
    if (value > 9 || index > (SIZE_MAX - value) / 10) return 2;
    index = index * 10 + value;
  }
  if (index >= pv_test_count) return 2;
  NumericReport outcome = pv_test_entries[index]();
  unsigned char bytes[5];
  size_t len;
  if (outcome.failed == 0) {
    bytes[0] = 'P';
    bytes[1] = '\n';
    len = 2;
  } else if (outcome.failed == 1) {
    uint32_t code = outcome.code;
    bytes[0] = 'F';
    for (size_t i = 0; i < 4; ++i) bytes[i + 1] = (unsigned char)(code >> (8 * i));
    len = 5;
  } else return 2;
#ifdef PROVERB_APPLE_TEST_LAUNCHER
  char mode[3];
  mode[0] = 'w';
  mode[1] = 'b';
  mode[2] = 0;
  FILE *out = fopen(argv[2], mode);
#else
  FILE *out = fopen(argv[2], "wb");
#endif
  if (!out) return 2;
  size_t prefix = fwrite(argv[3], 1, 32, out);
  size_t written = fwrite(bytes, 1, len, out);
  int closed = fclose(out);
  return prefix == 32 && written == len && closed == 0 ? 0 : 2;
}

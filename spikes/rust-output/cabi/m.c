#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
uint32_t sum_bytes(const uint8_t *data, size_t data_len, uint32_t seed);
int main(void){ uint8_t b[3]={1,2,3}; printf("%u %u\n", sum_bytes(b,3,10), sum_bytes(NULL,0,7)); }

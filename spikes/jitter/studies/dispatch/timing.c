#include <stdint.h>
uint64_t repeat(uint32_t (*bench)(uint32_t), uint32_t n) {
    uint64_t acc=0;
    for(uint32_t i=0;i<n;++i) acc+=bench(i);
    return acc;
}

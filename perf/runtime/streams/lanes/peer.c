#include <stdint.h>
#define KERNEL(name) uint32_t name(const uint8_t *x, const uint8_t *y, uint32_t n, uint32_t capacity, uint32_t unused)
#define COUNT(name, predicate) KERNEL(name) { \
    uint32_t count = 0; \
    for (uint32_t i=0; i<n; ++i) { uint32_t c=x[i]; count += (predicate); } \
    return count; }
COUNT(json, c=='{' || c=='}' || c=='[' || c==']' || c==',' || c==':')
COUNT(csv, c==',' || c=='\n' || c=='"')
COUNT(ascii, c>=128)
COUNT(base64, (c>='A' && c<='Z') || (c>='a' && c<='z') || (c>='0' && c<='9') || c=='+' || c=='/')
COUNT(dot, c*y[i])
COUNT(image, x[i & 65535])
COUNT(ring, x[(uintptr_t)i % capacity])
KERNEL(probe) {
    for (uint32_t i=0; i<n; ++i) if (!x[i]) return i;
    return n;
}
KERNEL(lz) {
    for (uint32_t i=0; i<n; ++i) if (x[i]!=y[i]) return i;
    return n;
}
KERNEL(decimal) {
    uint32_t sum=0;
    for (uint32_t i=0; i<n; i+=8) {
        uint32_t v=0;
        for (uint32_t k=0; k<8; ++k) v=v*10+x[i+k]-48;
        sum+=v;
    }
    return sum;
}

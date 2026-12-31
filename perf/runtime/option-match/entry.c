#include <stddef.h>
#include <stdint.h>

#ifdef OPTION_LAYOUT
extern size_t query_layout(uint32_t);

uint32_t bench(uint32_t n) {
    return (uint32_t)query_layout(n);
}
#else

extern uint32_t OPTION_ENTRY(uint32_t, const uint8_t *);

uint32_t bench(uint32_t n) {
    static const uint8_t payload = 0;
    return OPTION_ENTRY(n, &payload);
}
#endif

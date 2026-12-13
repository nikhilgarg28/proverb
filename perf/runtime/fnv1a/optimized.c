#include <stddef.h>
#include <stdint.h>

uint32_t bench(uint32_t n) {
    if (n <= 65536) {
        uint32_t hash = 2166136261u;
        uint32_t i = 0u;
        while (i < (n & 4294967292)) {
            hash = (hash ^ (i & 255)) * 16777619u;
            i = (i + 1);
            hash = (hash ^ (i & 255)) * 16777619u;
            i = (i + 1);
            hash = (hash ^ (i & 255)) * 16777619u;
            i = (i + 1);
            hash = (hash ^ (i & 255)) * 16777619u;
            i = (i + 1);
        }
        while (i < n) {
            hash = (hash ^ (i & 255)) * 16777619u;
            i = (i + 1);
        }
        return hash;
    } else {
        return UINT32_MAX;
    }
}

#include "bytes.h"
#include "leveldb.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    uint8_t data[64];
    for (size_t n = 0; n < sizeof(data); ++n) data[n] = (uint8_t)(n * 37 + 131);
    for (size_t n = 0; n <= sizeof(data); ++n) {
        Option_u8 x = byte(data, n, 4);
        uint32_t hash = hash_bytes(data, n, 42);
        printf("%d %" PRIu32 " %zu %" PRIu64 "\n", x.tag ? -1 : (int)x.some, hash,
               coding_varint_length(hash), coding_get_varint64(data, n).value);
    }
    return 0;
}

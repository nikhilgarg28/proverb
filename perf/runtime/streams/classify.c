// Same accepted languages and error value as the bounded kernels.
#include <stdint.h>
typedef uint8_t byte;
typedef uint32_t word;
#define FAIL UINT32_MAX

static word digit(byte c) {
    if ('A' <= c && c <= 'Z') return c - 'A';
    if ('a' <= c && c <= 'z') return c - 'a' + 26;
    if ('0' <= c && c <= '9') return c - '0' + 52;
    return c == '+' ? 62 : c == '/' ? 63 : 255;
}
static word hex(byte c) {
    if ('0' <= c && c <= '9') return c - '0';
    if ('A' <= c && c <= 'F') return c - 'A' + 10;
    if ('a' <= c && c <= 'f') return c - 'a' + 10;
    return 255;
}
static word width(byte b) {
    if (b < 128 || b >= 224) return 1;
    if (b >= 160 && b < 192) return b - 159;
    switch (b) {
        case 192: case 194: case 195: return 1;
        case 204: case 208: return 2;
        case 205: case 209: return 3;
        case 202: case 206: case 210: return 5;
        case 203: case 207: case 211: return 9;
        default: return 0;
    }
}
word bench(const byte *restrict x, byte *restrict y, word n, word limit, word op) {
    (void)limit;
    if (n > 2097152) return FAIL;
    word j = 0;
    switch (op) {
    case 0:
        if (n % 4) return FAIL;
        for (word i = 0; i < n; i += 4) {
            word a = digit(x[i]), b = digit(x[i+1]), c = digit(x[i+2]), d = digit(x[i+3]);
            if ((a | b | c | d) > 63) return FAIL;
            y[j++] = a << 2 | b >> 4;
            y[j++] = b << 4 | c >> 2;
            y[j++] = c << 6 | d;
        }
        return j;
    case 1:
        for (word i = 0; i < n; i++) {
            byte b = x[i];
            if (b == '%') {
                if (i + 2 >= n) return FAIL;
                word a = hex(x[i+1]), d = hex(x[i+2]);
                if ((a | d) > 15) return FAIL;
                b = a << 4 | d;
                i += 2;
            } else if (b == '+') b = ' ';
            y[j++] = b;
        }
        return j;
    case 2:
        for (word i = 0; i < n;) {
            byte b = x[i];
            word k = width(b);
            if (!k || i + k > n) return FAIL;
            y[j++] = b;
            i += k;
        }
        return j;
    case 3: {
        word need = 0, low = 128, high = 191;
        for (word i = 0; i < n; i++) {
            byte b = x[i];
            if (need) {
                if (b < low || b > high) return FAIL;
                need--;
                low = 128;
                high = 191;
            } else {
                j++;
                if (b < 128) continue;
                if (b < 194 || b > 244) return FAIL;
                need = b < 224 ? 1 : b < 240 ? 2 : 3;
                if (b == 224) low = 160;
                if (b == 237) high = 159;
                if (b == 240) low = 144;
                if (b == 244) high = 143;
            }
        }
        return need ? FAIL : j;
    }
    case 4:
        for (word i = 0; i < n; i++) y[i] = digit(x[i]);
        return n;
    case 5:
        for (word i = 0; i < n; i++) y[i] = hex(x[i]);
        return n;
    case 6:
        for (word i = 0; i < n; i++) y[i] = width(x[i]);
        return n;
    default: return FAIL;
    }
}

// Keep Python overhead outside short-buffer trials. All peers use the
// same opaque call and observable return value, with no cross-call LTO.
typedef word (*kernel)(const byte *, byte *, word, word, word);
word repeat(kernel fn, const byte *x, byte *y, word n, word op, word calls) {
    word sum = 0;
    for (word i = 0; i < calls; i++) sum += fn(x, y, n, 0, op);
    return sum;
}

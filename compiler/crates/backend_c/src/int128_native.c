/* Appended to generated C when the target compiler supports __int128. */
__extension__ typedef unsigned __int128 pv_u128;
__extension__ typedef __int128 pv_i128;
#define PV_I128_MAX ((pv_i128)(((pv_u128)1 << 127) - 1))
#define PV_I128_MIN (-PV_I128_MAX - 1)
/* File-scope initializers must be constant expressions. */
#define PV_INIT_U128(h, l) (((pv_u128)(h) << 64) | (l))
#define PV_INIT_I128(h, l) ((h) >> 63 ? -1 - (pv_i128)~PV_INIT_U128(h, l) : (pv_i128)PV_INIT_U128(h, l))
static inline pv_u128 pv_from_bits_u128(uint64_t hi, uint64_t lo) {
    return ((pv_u128)hi << 64) | lo;
}
static inline uint64_t pv_u128_hi(pv_u128 x) { return (uint64_t)(x >> 64); }
static inline uint64_t pv_u128_lo(pv_u128 x) { return (uint64_t)x; }
static inline pv_u128 pv_i128_bits(pv_i128 x) { return (pv_u128)x; }
static inline pv_i128 pv_decode_i128(pv_u128 x) {
    return x <= (pv_u128)PV_I128_MAX ? (pv_i128)x : -1 - (pv_i128)(~x);
}
static inline pv_i128 pv_from_bits_i128(uint64_t hi, uint64_t lo) {
    return pv_decode_i128(pv_from_bits_u128(hi, lo));
}
static inline bool pv_eq_u128(pv_u128 a, pv_u128 b) { return a == b; }
static inline bool pv_ne_u128(pv_u128 a, pv_u128 b) { return a != b; }
static inline bool pv_lt_u128(pv_u128 a, pv_u128 b) { return a < b; }
static inline bool pv_eq_i128(pv_i128 a, pv_i128 b) { return a == b; }
static inline bool pv_ne_i128(pv_i128 a, pv_i128 b) { return a != b; }
static inline bool pv_lt_i128(pv_i128 a, pv_i128 b) { return a < b; }
/* Overflow flags: whether the exact result does not fit. */
#define PV_WIDE_FLAGS(tag, ty) \
static inline bool pv_add_o_##tag(ty a, ty b) { ty r; return __builtin_add_overflow(a, b, &r); } \
static inline bool pv_sub_o_##tag(ty a, ty b) { ty r; return __builtin_sub_overflow(a, b, &r); } \
static inline bool pv_mul_o_##tag(ty a, ty b) { ty r; return __builtin_mul_overflow(a, b, &r); }
PV_WIDE_FLAGS(u128, pv_u128)
PV_WIDE_FLAGS(i128, pv_i128)
#undef PV_WIDE_FLAGS
#define PV_WIDE_CHECKED(tag, ty) \
static inline ty pv_add_##tag(ty a, ty b) { \
    ty r; if (__builtin_add_overflow(a, b, &r)) { pv_abort("integer addition overflow"); } return r; \
} \
static inline ty pv_sub_##tag(ty a, ty b) { \
    ty r; if (__builtin_sub_overflow(a, b, &r)) { pv_abort("integer subtraction overflow"); } return r; \
} \
static inline ty pv_mul_##tag(ty a, ty b) { \
    ty r; if (__builtin_mul_overflow(a, b, &r)) { pv_abort("integer multiplication overflow"); } return r; \
}
PV_WIDE_CHECKED(u128, pv_u128)
PV_WIDE_CHECKED(i128, pv_i128)
#undef PV_WIDE_CHECKED
static inline pv_u128 pv_div_u128(pv_u128 a, pv_u128 b) { if (b == 0) { pv_abort("integer division by zero"); } return a / b; }
static inline pv_i128 pv_div_i128(pv_i128 a, pv_i128 b) {
    if (b == 0) { pv_abort("integer division by zero"); }
    if (a == PV_I128_MIN && b == -1) { pv_abort("integer division overflow"); }
    return a / b;
}
static inline pv_u128 pv_mod_u128(pv_u128 a, pv_u128 b) { if (b == 0) { pv_abort("integer division by zero"); } return a % b; }
static inline pv_i128 pv_mod_i128(pv_i128 a, pv_i128 b) { if (b == 0) { pv_abort("integer division by zero"); } return b == -1 ? 0 : a % b; }
static inline pv_u128 pv_rawshl_u128(pv_u128 a, uint32_t count) { return a << count; }
static inline pv_u128 pv_rawshr_u128(pv_u128 a, uint32_t count) { return a >> count; }
static inline pv_i128 pv_rawshl_i128(pv_i128 a, uint32_t count) { return pv_decode_i128((pv_u128)a << count); }
static inline pv_i128 pv_rawshr_i128(pv_i128 a, uint32_t count) {
    return a < 0 ? -1 - (pv_i128)((pv_u128)(-(a + 1)) >> count) : (pv_i128)((pv_u128)a >> count);
}
static inline pv_u128 pv_band_u128(pv_u128 a, pv_u128 b) { return a & b; }
static inline pv_u128 pv_bor_u128(pv_u128 a, pv_u128 b) { return a | b; }
static inline pv_u128 pv_bxor_u128(pv_u128 a, pv_u128 b) { return a ^ b; }
static inline pv_i128 pv_band_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a & (pv_u128)b); }
static inline pv_i128 pv_bor_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a | (pv_u128)b); }
static inline pv_i128 pv_bxor_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a ^ (pv_u128)b); }

/* Wrapping: the result modulo 2^128; division by zero aborts
 * (issues/ir-primitive-modes.md). */
static inline pv_u128 pv_add_w_u128(pv_u128 a, pv_u128 b) { return a + b; }
static inline pv_u128 pv_sub_w_u128(pv_u128 a, pv_u128 b) { return a - b; }
static inline pv_u128 pv_mul_w_u128(pv_u128 a, pv_u128 b) { return a * b; }
static inline pv_i128 pv_add_w_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a + (pv_u128)b); }
static inline pv_i128 pv_sub_w_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a - (pv_u128)b); }
static inline pv_i128 pv_mul_w_i128(pv_i128 a, pv_i128 b) { return pv_decode_i128((pv_u128)a * (pv_u128)b); }
static inline pv_u128 pv_div_w_u128(pv_u128 a, pv_u128 b) {
    if (b == 0) { pv_abort("integer division by zero"); }
    return a / b;
}
static inline pv_u128 pv_mod_w_u128(pv_u128 a, pv_u128 b) {
    if (b == 0) { pv_abort("integer division by zero"); }
    return a % b;
}
static inline pv_i128 pv_div_w_i128(pv_i128 a, pv_i128 b) {
    if (b == 0) { pv_abort("integer division by zero"); }
    return a == PV_I128_MIN && b == -1 ? a : a / b;
}
static inline pv_i128 pv_mod_w_i128(pv_i128 a, pv_i128 b) {
    if (b == 0) { pv_abort("integer division by zero"); }
    return b == -1 ? 0 : a % b;
}
#undef PV_I128_MAX
#undef PV_I128_MIN

/* Bit counts of a 128-bit value (ops.int.bit-methods), from its halves. */
static inline uint32_t pv_ones_h64(uint64_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x >>= 1; } return n; }
static inline uint32_t pv_lz_h64(uint64_t x) { uint32_t n = 64; while (x) { n--; x >>= 1; } return n; }
static inline uint32_t pv_tz_h64(uint64_t x) { if (!x) return 64; uint32_t n = 0; while (!(x & 1u)) { n++; x >>= 1; } return n; }
static inline uint32_t pv_ones_u128(pv_u128 x) { return pv_ones_h64(pv_u128_hi(x)) + pv_ones_h64(pv_u128_lo(x)); }
static inline uint32_t pv_lz_u128(pv_u128 x) { uint64_t hi = pv_u128_hi(x); return hi ? pv_lz_h64(hi) : 64 + pv_lz_h64(pv_u128_lo(x)); }
static inline uint32_t pv_tz_u128(pv_u128 x) { uint64_t lo = pv_u128_lo(x); return lo ? pv_tz_h64(lo) : 64 + pv_tz_h64(pv_u128_hi(x)); }

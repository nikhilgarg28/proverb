/* Appended to generated C as the C11 implementation of wide integers.
 * Both types carry unsigned bits. Signed operations interpret the high bit
 * as a two's-complement sign without relying on the host's signed arithmetic. */
typedef pv_u128 pv_i128;
#define PV_INIT_U128(h, l) { .hi = (h), .lo = (l) }
#define PV_INIT_I128(h, l) PV_INIT_U128(h, l)

static inline pv_u128 pv_from_bits_u128(uint64_t hi, uint64_t lo) {
    return (pv_u128){.hi = hi, .lo = lo};
}
static inline pv_i128 pv_from_bits_i128(uint64_t hi, uint64_t lo) {
    return pv_from_bits_u128(hi, lo);
}
static inline uint64_t pv_u128_hi(pv_u128 x) { return x.hi; }
static inline uint64_t pv_u128_lo(pv_u128 x) { return x.lo; }
static inline pv_u128 pv_i128_bits(pv_i128 x) { return x; }
static inline bool pv_wide_negative(pv_i128 x) { return (x.hi >> 63) != 0; }

static inline bool pv_eq_u128(pv_u128 a, pv_u128 b) {
    return a.hi == b.hi && a.lo == b.lo;
}
static inline bool pv_ne_u128(pv_u128 a, pv_u128 b) { return !pv_eq_u128(a, b); }
static inline bool pv_lt_u128(pv_u128 a, pv_u128 b) {
    return a.hi != b.hi ? a.hi < b.hi : a.lo < b.lo;
}
static inline bool pv_eq_i128(pv_i128 a, pv_i128 b) { return pv_eq_u128(a, b); }
static inline bool pv_ne_i128(pv_i128 a, pv_i128 b) { return pv_ne_u128(a, b); }
static inline bool pv_lt_i128(pv_i128 a, pv_i128 b) {
    bool negative_a = pv_wide_negative(a), negative_b = pv_wide_negative(b);
    return negative_a != negative_b ? negative_a : pv_lt_u128(a, b);
}

static inline pv_u128 pv_wide_add_bits(pv_u128 a, pv_u128 b) {
    uint64_t lo = a.lo + b.lo;
    return pv_from_bits_u128(a.hi + b.hi + (lo < a.lo), lo);
}
static inline pv_u128 pv_wide_sub_bits(pv_u128 a, pv_u128 b) {
    return pv_from_bits_u128(a.hi - b.hi - (a.lo < b.lo), a.lo - b.lo);
}
static inline pv_u128 pv_wide_neg_bits(pv_u128 a) {
    return pv_wide_sub_bits(pv_from_bits_u128(0, 0), a);
}
/* Multiply two words exactly. Each intermediate sums at most a 32x32
 * product and one 32-bit carry, except for the final high word. */
static inline pv_u128 pv_wide_mul_words(uint64_t a, uint64_t b) {
    uint64_t a_lo = (uint32_t)a, a_hi = a >> 32;
    uint64_t b_lo = (uint32_t)b, b_hi = b >> 32;
    uint64_t low_product = a_lo * b_lo;
    uint64_t cross_a = a_hi * b_lo + (low_product >> 32);
    uint64_t cross_b = a_lo * b_hi + (uint32_t)cross_a;
    uint64_t hi = a_hi * b_hi + (cross_a >> 32) + (cross_b >> 32);
    uint64_t lo = (cross_b << 32) | (uint32_t)low_product;
    return pv_from_bits_u128(hi, lo);
}
static inline pv_u128 pv_wide_magnitude(pv_i128 a) {
    return pv_wide_negative(a) ? pv_wide_neg_bits(a) : a;
}
/* The count is below 128 (the callers in lib.rs see to it). The split at 64 and the early return
 * ensure every individual C word shift uses a count in 0..63. */
static inline pv_u128 pv_rawshl_u128(pv_u128 a, uint32_t count) {
    if (count == 0) return a;
    if (count >= 64) return pv_from_bits_u128(a.lo << (count - 64), 0);
    return pv_from_bits_u128((a.hi << count) | (a.lo >> (64 - count)), a.lo << count);
}
static inline pv_u128 pv_rawshr_u128(pv_u128 a, uint32_t count) {
    if (count == 0) return a;
    if (count >= 64) return pv_from_bits_u128(0, a.hi >> (count - 64));
    return pv_from_bits_u128(a.hi >> count, (a.lo >> count) | (a.hi << (64 - count)));
}
static inline pv_i128 pv_rawshl_i128(pv_i128 a, uint32_t count) { return pv_rawshl_u128(a, count); }
static inline pv_i128 pv_rawshr_i128(pv_i128 a, uint32_t count) {
    /* Arithmetic right shift of negative bits is ~(~a >> count). */
    if (!pv_wide_negative(a)) return pv_rawshr_u128(a, count);
    pv_u128 r = pv_rawshr_u128(pv_from_bits_u128(~a.hi, ~a.lo), count);
    return pv_from_bits_i128(~r.hi, ~r.lo);
}

typedef struct {
    pv_u128 quotient;
    pv_u128 remainder;
} pv_wide_quot_rem;

/* The divisor is proved nonzero by the core. Align its leading bit below
 * the numerator, then subtract its shifted copies from largest to smallest. */
static inline pv_wide_quot_rem pv_wide_divmod(pv_u128 n, pv_u128 d) {
    if (pv_lt_u128(n, d)) return (pv_wide_quot_rem){{0, 0}, n};
    if (n.hi == 0) return (pv_wide_quot_rem){
        pv_from_bits_u128(0, n.lo / d.lo), pv_from_bits_u128(0, n.lo % d.lo)
    };

    uint32_t shift = 0;
    pv_u128 half = pv_rawshr_u128(n, 1);
    while (!pv_lt_u128(half, d)) {
        d = pv_rawshl_u128(d, 1);
        ++shift;
    }
    pv_u128 q = {0, 0};
    for (;;) {
        q = pv_rawshl_u128(q, 1);
        if (!pv_lt_u128(n, d)) {
            n = pv_wide_sub_bits(n, d);
            q.lo |= 1;
        }
        if (shift == 0) break;
        d = pv_rawshr_u128(d, 1);
        --shift;
    }
    return (pv_wide_quot_rem){q, n};
}
static inline pv_u128 pv_div_u128(pv_u128 a, pv_u128 b) {
    if (b.hi == 0 && b.lo == 0) { pv_abort("integer division by zero"); }
    return pv_wide_divmod(a, b).quotient;
}
static inline pv_u128 pv_mod_u128(pv_u128 a, pv_u128 b) {
    if (b.hi == 0 && b.lo == 0) { pv_abort("integer division by zero"); }
    return pv_wide_divmod(a, b).remainder;
}
static inline pv_i128 pv_div_i128(pv_i128 a, pv_i128 b) {
    if (pv_eq_i128(a, pv_from_bits_i128(UINT64_C(1) << 63, 0)) &&
        pv_eq_i128(b, pv_from_bits_i128(UINT64_MAX, UINT64_MAX)))
        pv_abort("integer division overflow");
    pv_u128 q = pv_div_u128(pv_wide_magnitude(a), pv_wide_magnitude(b));
    return pv_wide_negative(a) != pv_wide_negative(b) ? pv_wide_neg_bits(q) : q;
}
static inline pv_i128 pv_mod_i128(pv_i128 a, pv_i128 b) {
    /* MIN % -1 is 0: the magnitude of MIN divides evenly. */
    pv_u128 r = pv_mod_u128(pv_wide_magnitude(a), pv_wide_magnitude(b));
    return pv_wide_negative(a) ? pv_wide_neg_bits(r) : r;
}

static inline pv_u128 pv_band_u128(pv_u128 a, pv_u128 b) { return pv_from_bits_u128(a.hi & b.hi, a.lo & b.lo); }
static inline pv_u128 pv_bor_u128(pv_u128 a, pv_u128 b) { return pv_from_bits_u128(a.hi | b.hi, a.lo | b.lo); }
static inline pv_u128 pv_bxor_u128(pv_u128 a, pv_u128 b) { return pv_from_bits_u128(a.hi ^ b.hi, a.lo ^ b.lo); }
static inline pv_i128 pv_band_i128(pv_i128 a, pv_i128 b) { return pv_band_u128(a, b); }
static inline pv_i128 pv_bor_i128(pv_i128 a, pv_i128 b) { return pv_bor_u128(a, b); }
static inline pv_i128 pv_bxor_i128(pv_i128 a, pv_i128 b) { return pv_bxor_u128(a, b); }

/* Division by zero aborts in every mode (issues/ir-primitive-modes.md). */
static inline pv_u128 pv_wide_nonzero(pv_u128 b) {
    if (b.hi == 0 && b.lo == 0) { pv_abort("integer division by zero"); }
    return b;
}
/* Wrapping: the result modulo 2^128. */
static inline pv_u128 pv_wide_mul_bits(pv_u128 a, pv_u128 b) {
    pv_u128 r = pv_wide_mul_words(a.lo, b.lo);
    r.hi += a.hi * b.lo + a.lo * b.hi;
    return r;
}
static inline pv_u128 pv_add_w_u128(pv_u128 a, pv_u128 b) { return pv_wide_add_bits(a, b); }
static inline pv_u128 pv_sub_w_u128(pv_u128 a, pv_u128 b) { return pv_wide_sub_bits(a, b); }
static inline pv_u128 pv_mul_w_u128(pv_u128 a, pv_u128 b) { return pv_wide_mul_bits(a, b); }
static inline pv_i128 pv_add_w_i128(pv_i128 a, pv_i128 b) { return pv_wide_add_bits(a, b); }
static inline pv_i128 pv_sub_w_i128(pv_i128 a, pv_i128 b) { return pv_wide_sub_bits(a, b); }
static inline pv_i128 pv_mul_w_i128(pv_i128 a, pv_i128 b) { return pv_wide_mul_bits(a, b); }
static inline pv_u128 pv_div_w_u128(pv_u128 a, pv_u128 b) { return pv_div_u128(a, pv_wide_nonzero(b)); }
static inline pv_u128 pv_mod_w_u128(pv_u128 a, pv_u128 b) { return pv_mod_u128(a, pv_wide_nonzero(b)); }
static inline pv_i128 pv_div_w_i128(pv_i128 a, pv_i128 b) {
    pv_u128 q = pv_div_u128(pv_wide_magnitude(a), pv_wide_magnitude(pv_wide_nonzero(b)));
    return pv_wide_negative(a) != pv_wide_negative(b) ? pv_wide_neg_bits(q) : q;
}
static inline pv_i128 pv_mod_w_i128(pv_i128 a, pv_i128 b) {
    pv_u128 r = pv_mod_u128(pv_wide_magnitude(a), pv_wide_magnitude(pv_wide_nonzero(b)));
    return pv_wide_negative(a) ? pv_wide_neg_bits(r) : r;
}

/* Overflow flags: whether the exact result does not fit. The checked
 * operation aborts on its flag (issues/ir-primitive-modes.md). */
static inline bool pv_add_o_u128(pv_u128 a, pv_u128 b) { return pv_lt_u128(pv_wide_add_bits(a, b), a); }
static inline bool pv_sub_o_u128(pv_u128 a, pv_u128 b) { return pv_lt_u128(a, b); }
static inline bool pv_add_o_i128(pv_i128 a, pv_i128 b) {
    bool sign = pv_wide_negative(a);
    return sign == pv_wide_negative(b) && sign != pv_wide_negative(pv_wide_add_bits(a, b));
}
static inline bool pv_sub_o_i128(pv_i128 a, pv_i128 b) {
    bool sign = pv_wide_negative(a);
    return sign != pv_wide_negative(b) && sign != pv_wide_negative(pv_wide_sub_bits(a, b));
}
static inline bool pv_mul_o_u128(pv_u128 a, pv_u128 b) {
    if (a.hi != 0 && b.hi != 0) return true;
    pv_u128 r = pv_wide_mul_words(a.lo, b.lo);
    /* At most one cross product can be nonzero after the high x high test. */
    pv_u128 cross = a.hi != 0 ? pv_wide_mul_words(a.hi, b.lo)
                              : pv_wide_mul_words(a.lo, b.hi);
    return cross.hi != 0 || cross.lo > UINT64_MAX - r.hi;
}
static inline bool pv_mul_o_i128(pv_i128 a, pv_i128 b) {
    pv_u128 x = pv_wide_magnitude(a), y = pv_wide_magnitude(b);
    if (pv_mul_o_u128(x, y)) return true;
    bool negative = pv_wide_negative(a) != pv_wide_negative(b);
    pv_u128 limit = negative ? pv_from_bits_u128(UINT64_C(1) << 63, 0)
                             : pv_from_bits_u128(UINT64_MAX >> 1, UINT64_MAX);
    return pv_lt_u128(limit, pv_wide_mul_bits(x, y));
}
#define PV_WIDE_CHECKED(tag, ty) \
static inline ty pv_add_##tag(ty a, ty b) { \
    if (pv_add_o_##tag(a, b)) { pv_abort("integer addition overflow"); } return pv_add_w_##tag(a, b); \
} \
static inline ty pv_sub_##tag(ty a, ty b) { \
    if (pv_sub_o_##tag(a, b)) { pv_abort("integer subtraction overflow"); } return pv_sub_w_##tag(a, b); \
} \
static inline ty pv_mul_##tag(ty a, ty b) { \
    if (pv_mul_o_##tag(a, b)) { pv_abort("integer multiplication overflow"); } return pv_mul_w_##tag(a, b); \
}
PV_WIDE_CHECKED(u128, pv_u128)
PV_WIDE_CHECKED(i128, pv_i128)
#undef PV_WIDE_CHECKED

/* Bit counts of a 128-bit value (ops.int.bit-methods), from its halves. */
static inline uint32_t pv_ones_h64(uint64_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x >>= 1; } return n; }
static inline uint32_t pv_lz_h64(uint64_t x) { uint32_t n = 64; while (x) { n--; x >>= 1; } return n; }
static inline uint32_t pv_tz_h64(uint64_t x) { if (!x) return 64; uint32_t n = 0; while (!(x & 1u)) { n++; x >>= 1; } return n; }
static inline uint32_t pv_ones_u128(pv_u128 x) { return pv_ones_h64(pv_u128_hi(x)) + pv_ones_h64(pv_u128_lo(x)); }
static inline uint32_t pv_lz_u128(pv_u128 x) { uint64_t hi = pv_u128_hi(x); return hi ? pv_lz_h64(hi) : 64 + pv_lz_h64(pv_u128_lo(x)); }
static inline uint32_t pv_tz_u128(pv_u128 x) { uint64_t lo = pv_u128_lo(x); return lo ? pv_tz_h64(lo) : 64 + pv_tz_h64(pv_u128_hi(x)); }

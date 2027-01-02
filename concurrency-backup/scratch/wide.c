/* Generated from checked Proverb core. Internal C11 representation. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
typedef void pv_unit;
typedef void (*pv_foreign)(void);
#if defined(__clang__) || defined(__GNUC__)
# define PV_UNREACHABLE() __builtin_unreachable()
#elif defined(_MSC_VER)
# define PV_UNREACHABLE() __assume(0)
#else
# define PV_UNREACHABLE() do {} while (1)
#endif
#if defined(_MSC_VER) && !defined(__clang__)
# define PV_THREAD_LOCAL __declspec(thread)
#else
# define PV_THREAD_LOCAL _Thread_local
#endif
/* A declaration of the C symbol `name` under another name. */
#define PV_TEXT(x) #x
#define PV_TEXT_OF(x) PV_TEXT(x)
#define PV_SYMBOL(name) __asm__(PV_TEXT_OF(__USER_LABEL_PREFIX__) #name)
/* The address of a value with no bytes: a pointer is never null. */
#define PV_NO_BYTES ((void *)(UINTPTR_MAX / 2 + 1))
_Noreturn static inline void pv_abort(const char *reason) {
  fputs("proverb: ", stderr); fputs(reason, stderr); fputc('\n', stderr);
  abort();
}
static inline uint32_t pv_add(uint32_t a, uint32_t b) {
  uint64_t r = (uint64_t)a + b;
  if (r > UINT32_MAX) pv_abort("integer addition overflow");
  return (uint32_t)r;
}
static inline uint32_t pv_sub(uint32_t a, uint32_t b) {
  if (a < b) pv_abort("integer subtraction overflow");
  return a - b;
}
static inline uint32_t pv_mul(uint32_t a, uint32_t b) {
  uint64_t r = (uint64_t)a * b;
  if (r > UINT32_MAX) pv_abort("integer multiplication overflow");
  return (uint32_t)r;
}
static inline int8_t pv_decode_i8(uint8_t x) { return x <= INT8_MAX ? (int8_t)x : (int8_t)(-1 - (int8_t)(UINT8_MAX - x)); }
static inline int16_t pv_decode_i16(uint16_t x) { return x <= INT16_MAX ? (int16_t)x : (int16_t)(-1 - (int16_t)(UINT16_MAX - x)); }
static inline int32_t pv_decode_i32(uint32_t x) { return x <= INT32_MAX ? (int32_t)x : (int32_t)(-1 - (int32_t)(UINT32_MAX - x)); }
static inline int64_t pv_decode_i64(uint64_t x) { return x <= INT64_MAX ? (int64_t)x : (int64_t)(-1 - (int64_t)(UINT64_MAX - x)); }
static inline bool pv_add_o_u8(uint8_t a, uint8_t b) { return (uint64_t)b > (uint64_t)UINT8_MAX - a; }
static inline bool pv_sub_o_u8(uint8_t a, uint8_t b) { return a < b; }
static inline bool pv_mul_o_u8(uint8_t a, uint8_t b) { return b && (uint64_t)a > (uint64_t)UINT8_MAX / b; }
static inline uint8_t pv_add_u8(uint8_t a, uint8_t b) { if (pv_add_o_u8(a, b)) pv_abort("integer addition overflow"); return (uint8_t)((uint64_t)a + b); }
static inline uint8_t pv_sub_u8(uint8_t a, uint8_t b) { if (pv_sub_o_u8(a, b)) pv_abort("integer subtraction overflow"); return (uint8_t)(a - b); }
static inline uint8_t pv_mul_u8(uint8_t a, uint8_t b) { if (pv_mul_o_u8(a, b)) pv_abort("integer multiplication overflow"); return (uint8_t)((uint64_t)a * b); }
static inline uint8_t pv_div_u8(uint8_t a, uint8_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint8_t)(a / b); }
static inline uint8_t pv_mod_u8(uint8_t a, uint8_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint8_t)(a % b); }
static inline uint8_t pv_band_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint8_t)a & (uint8_t)b); }
static inline uint8_t pv_bor_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint8_t)a | (uint8_t)b); }
static inline uint8_t pv_bxor_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint8_t)a ^ (uint8_t)b); }
static inline uint8_t pv_shr_u8(uint8_t a, uint32_t b) { if (b >= 8) return 0; return (uint8_t)(a >> b); }
static inline uint8_t pv_shl_w_u8(uint8_t a, uint32_t b) { if (b >= 8) return 0; return (uint8_t)((uint64_t)(uint8_t)a << b); }
static inline uint8_t pv_shl_p_u8(uint8_t a, uint32_t b) { if (b >= 8) return 0; return (uint8_t)((uint64_t)(uint8_t)a << b); }
static inline bool pv_shl_o_u8(uint8_t a, uint32_t b) { return a != 0 && (b >= 8 || pv_shr_u8(pv_shl_w_u8(a, b), b) != a); }
static inline uint8_t pv_shl_u8(uint8_t a, uint32_t b) { if (pv_shl_o_u8(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_u8(a, b); }
static inline uint32_t pv_count_u8(uint8_t b) { return b; }
static inline uint32_t pv_ones_u8(uint8_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x = (uint8_t)(x >> 1); } return n; }
static inline uint32_t pv_lz_u8(uint8_t x) { uint32_t n = 8; while (x) { n--; x = (uint8_t)(x >> 1); } return n; }
static inline uint32_t pv_tz_u8(uint8_t x) { if (!x) return 8; uint32_t n = 0; while (!(x & 1u)) { n++; x = (uint8_t)(x >> 1); } return n; }
static inline uint8_t pv_add_w_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a + (uint64_t)(uint8_t)b); }
static inline uint8_t pv_sub_w_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a - (uint64_t)(uint8_t)b); }
static inline uint8_t pv_mul_w_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a * (uint64_t)(uint8_t)b); }
static inline uint8_t pv_div_w_u8(uint8_t a, uint8_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint8_t)(a / b); }
static inline uint8_t pv_mod_w_u8(uint8_t a, uint8_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint8_t)(a % b); }
static inline uint8_t pv_add_p_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a + (uint64_t)(uint8_t)b); }
static inline uint8_t pv_sub_p_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a - (uint64_t)(uint8_t)b); }
static inline uint8_t pv_mul_p_u8(uint8_t a, uint8_t b) { return (uint8_t)((uint64_t)(uint8_t)a * (uint64_t)(uint8_t)b); }
static inline uint8_t pv_div_p_u8(uint8_t a, uint8_t b) { return (uint8_t)(a / b); }
static inline uint8_t pv_mod_p_u8(uint8_t a, uint8_t b) { return (uint8_t)(a % b); }
static inline uint8_t pv_not_u8(uint8_t a) { return (uint8_t)(~(uint8_t)a); }
static inline bool pv_add_o_i8(int8_t a, int8_t b) { return (b > 0 && a > INT8_MAX - b) || (b < 0 && a < INT8_MIN - b); }
static inline bool pv_sub_o_i8(int8_t a, int8_t b) { return (b < 0 && a > INT8_MAX + b) || (b > 0 && a < INT8_MIN + b); }
static inline bool pv_mul_o_i8(int8_t a, int8_t b) { uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); uint64_t limit = (uint64_t)INT8_MAX + (uint64_t)neg; return y && x > limit / y; }
static inline int8_t pv_add_i8(int8_t a, int8_t b) { if (pv_add_o_i8(a, b)) pv_abort("integer addition overflow"); return (int8_t)(a + b); }
static inline int8_t pv_sub_i8(int8_t a, int8_t b) { if (pv_sub_o_i8(a, b)) pv_abort("integer subtraction overflow"); return (int8_t)(a - b); }
static inline int8_t pv_mul_i8(int8_t a, int8_t b) { if (pv_mul_o_i8(a, b)) pv_abort("integer multiplication overflow"); uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); return pv_decode_i8((uint8_t)(neg ? UINT64_C(0) - x*y : x*y)); }
static inline int8_t pv_div_i8(int8_t a, int8_t b) { if (b == 0) pv_abort("integer division by zero"); if (a == INT8_MIN && b == -1) pv_abort("integer division overflow"); return (int8_t)(a / b); }
static inline int8_t pv_mod_i8(int8_t a, int8_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int8_t)(a % b); }
static inline int8_t pv_band_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint8_t)a & (uint8_t)b)); }
static inline int8_t pv_bor_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint8_t)a | (uint8_t)b)); }
static inline int8_t pv_bxor_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint8_t)a ^ (uint8_t)b)); }
static inline int8_t pv_shr_i8(int8_t a, uint32_t b) { if (b >= 8) return a < 0 ? -1 : 0; return a < 0 ? (int8_t)(-1 - (int8_t)((uint64_t)(-(a + 1)) >> b)) : (int8_t)((uint64_t)a >> b); }
static inline int8_t pv_shl_w_i8(int8_t a, uint32_t b) { if (b >= 8) return 0; return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a << b)); }
static inline int8_t pv_shl_p_i8(int8_t a, uint32_t b) { if (b >= 8) return 0; return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a << b)); }
static inline bool pv_shl_o_i8(int8_t a, uint32_t b) { return a != 0 && (b >= 8 || pv_shr_i8(pv_shl_w_i8(a, b), b) != a); }
static inline int8_t pv_shl_i8(int8_t a, uint32_t b) { if (pv_shl_o_i8(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_i8(a, b); }
static inline uint32_t pv_count_i8(int8_t b) { if (b < 0) pv_abort("negative shift count"); return (uint32_t)b; }
static inline int8_t pv_add_w_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a + (uint64_t)(uint8_t)b)); }
static inline int8_t pv_sub_w_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a - (uint64_t)(uint8_t)b)); }
static inline int8_t pv_mul_w_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a * (uint64_t)(uint8_t)b)); }
static inline int8_t pv_div_w_i8(int8_t a, int8_t b) { if (b == 0) pv_abort("integer division by zero"); return a == INT8_MIN && b == -1 ? a : (int8_t)(a / b); }
static inline int8_t pv_mod_w_i8(int8_t a, int8_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int8_t)(a % b); }
static inline int8_t pv_add_p_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a + (uint64_t)(uint8_t)b)); }
static inline int8_t pv_sub_p_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a - (uint64_t)(uint8_t)b)); }
static inline int8_t pv_mul_p_i8(int8_t a, int8_t b) { return pv_decode_i8((uint8_t)((uint64_t)(uint8_t)a * (uint64_t)(uint8_t)b)); }
static inline int8_t pv_div_p_i8(int8_t a, int8_t b) { return (int8_t)(a / b); }
static inline int8_t pv_mod_p_i8(int8_t a, int8_t b) { return b == -1 ? 0 : (int8_t)(a % b); }
static inline int8_t pv_not_i8(int8_t a) { return pv_decode_i8((uint8_t)(~(uint8_t)a)); }
static inline bool pv_neg_o_i8(int8_t a) { return a == INT8_MIN; }
static inline int8_t pv_neg_i8(int8_t a) { if (pv_neg_o_i8(a)) pv_abort("integer negation overflow"); return (int8_t)-a; }
static inline int8_t pv_neg_w_i8(int8_t a) { return pv_decode_i8((uint8_t)(UINT64_C(0) - (uint64_t)(uint8_t)a)); }
static inline int8_t pv_neg_p_i8(int8_t a) { return pv_decode_i8((uint8_t)(UINT64_C(0) - (uint64_t)(uint8_t)a)); }
static inline bool pv_add_o_u16(uint16_t a, uint16_t b) { return (uint64_t)b > (uint64_t)UINT16_MAX - a; }
static inline bool pv_sub_o_u16(uint16_t a, uint16_t b) { return a < b; }
static inline bool pv_mul_o_u16(uint16_t a, uint16_t b) { return b && (uint64_t)a > (uint64_t)UINT16_MAX / b; }
static inline uint16_t pv_add_u16(uint16_t a, uint16_t b) { if (pv_add_o_u16(a, b)) pv_abort("integer addition overflow"); return (uint16_t)((uint64_t)a + b); }
static inline uint16_t pv_sub_u16(uint16_t a, uint16_t b) { if (pv_sub_o_u16(a, b)) pv_abort("integer subtraction overflow"); return (uint16_t)(a - b); }
static inline uint16_t pv_mul_u16(uint16_t a, uint16_t b) { if (pv_mul_o_u16(a, b)) pv_abort("integer multiplication overflow"); return (uint16_t)((uint64_t)a * b); }
static inline uint16_t pv_div_u16(uint16_t a, uint16_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint16_t)(a / b); }
static inline uint16_t pv_mod_u16(uint16_t a, uint16_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint16_t)(a % b); }
static inline uint16_t pv_band_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint16_t)a & (uint16_t)b); }
static inline uint16_t pv_bor_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint16_t)a | (uint16_t)b); }
static inline uint16_t pv_bxor_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint16_t)a ^ (uint16_t)b); }
static inline uint16_t pv_shr_u16(uint16_t a, uint32_t b) { if (b >= 16) return 0; return (uint16_t)(a >> b); }
static inline uint16_t pv_shl_w_u16(uint16_t a, uint32_t b) { if (b >= 16) return 0; return (uint16_t)((uint64_t)(uint16_t)a << b); }
static inline uint16_t pv_shl_p_u16(uint16_t a, uint32_t b) { if (b >= 16) return 0; return (uint16_t)((uint64_t)(uint16_t)a << b); }
static inline bool pv_shl_o_u16(uint16_t a, uint32_t b) { return a != 0 && (b >= 16 || pv_shr_u16(pv_shl_w_u16(a, b), b) != a); }
static inline uint16_t pv_shl_u16(uint16_t a, uint32_t b) { if (pv_shl_o_u16(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_u16(a, b); }
static inline uint32_t pv_count_u16(uint16_t b) { return b > 255 ? 255 : (uint32_t)b; }
static inline uint32_t pv_ones_u16(uint16_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x = (uint16_t)(x >> 1); } return n; }
static inline uint32_t pv_lz_u16(uint16_t x) { uint32_t n = 16; while (x) { n--; x = (uint16_t)(x >> 1); } return n; }
static inline uint32_t pv_tz_u16(uint16_t x) { if (!x) return 16; uint32_t n = 0; while (!(x & 1u)) { n++; x = (uint16_t)(x >> 1); } return n; }
static inline uint16_t pv_add_w_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a + (uint64_t)(uint16_t)b); }
static inline uint16_t pv_sub_w_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a - (uint64_t)(uint16_t)b); }
static inline uint16_t pv_mul_w_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a * (uint64_t)(uint16_t)b); }
static inline uint16_t pv_div_w_u16(uint16_t a, uint16_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint16_t)(a / b); }
static inline uint16_t pv_mod_w_u16(uint16_t a, uint16_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint16_t)(a % b); }
static inline uint16_t pv_add_p_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a + (uint64_t)(uint16_t)b); }
static inline uint16_t pv_sub_p_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a - (uint64_t)(uint16_t)b); }
static inline uint16_t pv_mul_p_u16(uint16_t a, uint16_t b) { return (uint16_t)((uint64_t)(uint16_t)a * (uint64_t)(uint16_t)b); }
static inline uint16_t pv_div_p_u16(uint16_t a, uint16_t b) { return (uint16_t)(a / b); }
static inline uint16_t pv_mod_p_u16(uint16_t a, uint16_t b) { return (uint16_t)(a % b); }
static inline uint16_t pv_not_u16(uint16_t a) { return (uint16_t)(~(uint16_t)a); }
static inline bool pv_add_o_i16(int16_t a, int16_t b) { return (b > 0 && a > INT16_MAX - b) || (b < 0 && a < INT16_MIN - b); }
static inline bool pv_sub_o_i16(int16_t a, int16_t b) { return (b < 0 && a > INT16_MAX + b) || (b > 0 && a < INT16_MIN + b); }
static inline bool pv_mul_o_i16(int16_t a, int16_t b) { uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); uint64_t limit = (uint64_t)INT16_MAX + (uint64_t)neg; return y && x > limit / y; }
static inline int16_t pv_add_i16(int16_t a, int16_t b) { if (pv_add_o_i16(a, b)) pv_abort("integer addition overflow"); return (int16_t)(a + b); }
static inline int16_t pv_sub_i16(int16_t a, int16_t b) { if (pv_sub_o_i16(a, b)) pv_abort("integer subtraction overflow"); return (int16_t)(a - b); }
static inline int16_t pv_mul_i16(int16_t a, int16_t b) { if (pv_mul_o_i16(a, b)) pv_abort("integer multiplication overflow"); uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); return pv_decode_i16((uint16_t)(neg ? UINT64_C(0) - x*y : x*y)); }
static inline int16_t pv_div_i16(int16_t a, int16_t b) { if (b == 0) pv_abort("integer division by zero"); if (a == INT16_MIN && b == -1) pv_abort("integer division overflow"); return (int16_t)(a / b); }
static inline int16_t pv_mod_i16(int16_t a, int16_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int16_t)(a % b); }
static inline int16_t pv_band_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint16_t)a & (uint16_t)b)); }
static inline int16_t pv_bor_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint16_t)a | (uint16_t)b)); }
static inline int16_t pv_bxor_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint16_t)a ^ (uint16_t)b)); }
static inline int16_t pv_shr_i16(int16_t a, uint32_t b) { if (b >= 16) return a < 0 ? -1 : 0; return a < 0 ? (int16_t)(-1 - (int16_t)((uint64_t)(-(a + 1)) >> b)) : (int16_t)((uint64_t)a >> b); }
static inline int16_t pv_shl_w_i16(int16_t a, uint32_t b) { if (b >= 16) return 0; return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a << b)); }
static inline int16_t pv_shl_p_i16(int16_t a, uint32_t b) { if (b >= 16) return 0; return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a << b)); }
static inline bool pv_shl_o_i16(int16_t a, uint32_t b) { return a != 0 && (b >= 16 || pv_shr_i16(pv_shl_w_i16(a, b), b) != a); }
static inline int16_t pv_shl_i16(int16_t a, uint32_t b) { if (pv_shl_o_i16(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_i16(a, b); }
static inline uint32_t pv_count_i16(int16_t b) { if (b < 0) pv_abort("negative shift count"); return b > 255 ? 255 : (uint32_t)b; }
static inline int16_t pv_add_w_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a + (uint64_t)(uint16_t)b)); }
static inline int16_t pv_sub_w_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a - (uint64_t)(uint16_t)b)); }
static inline int16_t pv_mul_w_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a * (uint64_t)(uint16_t)b)); }
static inline int16_t pv_div_w_i16(int16_t a, int16_t b) { if (b == 0) pv_abort("integer division by zero"); return a == INT16_MIN && b == -1 ? a : (int16_t)(a / b); }
static inline int16_t pv_mod_w_i16(int16_t a, int16_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int16_t)(a % b); }
static inline int16_t pv_add_p_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a + (uint64_t)(uint16_t)b)); }
static inline int16_t pv_sub_p_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a - (uint64_t)(uint16_t)b)); }
static inline int16_t pv_mul_p_i16(int16_t a, int16_t b) { return pv_decode_i16((uint16_t)((uint64_t)(uint16_t)a * (uint64_t)(uint16_t)b)); }
static inline int16_t pv_div_p_i16(int16_t a, int16_t b) { return (int16_t)(a / b); }
static inline int16_t pv_mod_p_i16(int16_t a, int16_t b) { return b == -1 ? 0 : (int16_t)(a % b); }
static inline int16_t pv_not_i16(int16_t a) { return pv_decode_i16((uint16_t)(~(uint16_t)a)); }
static inline bool pv_neg_o_i16(int16_t a) { return a == INT16_MIN; }
static inline int16_t pv_neg_i16(int16_t a) { if (pv_neg_o_i16(a)) pv_abort("integer negation overflow"); return (int16_t)-a; }
static inline int16_t pv_neg_w_i16(int16_t a) { return pv_decode_i16((uint16_t)(UINT64_C(0) - (uint64_t)(uint16_t)a)); }
static inline int16_t pv_neg_p_i16(int16_t a) { return pv_decode_i16((uint16_t)(UINT64_C(0) - (uint64_t)(uint16_t)a)); }
static inline bool pv_add_o_u32(uint32_t a, uint32_t b) { return (uint64_t)b > (uint64_t)UINT32_MAX - a; }
static inline bool pv_sub_o_u32(uint32_t a, uint32_t b) { return a < b; }
static inline bool pv_mul_o_u32(uint32_t a, uint32_t b) { return b && (uint64_t)a > (uint64_t)UINT32_MAX / b; }
static inline uint32_t pv_add_u32(uint32_t a, uint32_t b) { if (pv_add_o_u32(a, b)) pv_abort("integer addition overflow"); return (uint32_t)((uint64_t)a + b); }
static inline uint32_t pv_sub_u32(uint32_t a, uint32_t b) { if (pv_sub_o_u32(a, b)) pv_abort("integer subtraction overflow"); return (uint32_t)(a - b); }
static inline uint32_t pv_mul_u32(uint32_t a, uint32_t b) { if (pv_mul_o_u32(a, b)) pv_abort("integer multiplication overflow"); return (uint32_t)((uint64_t)a * b); }
static inline uint32_t pv_div_u32(uint32_t a, uint32_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint32_t)(a / b); }
static inline uint32_t pv_mod_u32(uint32_t a, uint32_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint32_t)(a % b); }
static inline uint32_t pv_band_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint32_t)a & (uint32_t)b); }
static inline uint32_t pv_bor_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint32_t)a | (uint32_t)b); }
static inline uint32_t pv_bxor_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint32_t)a ^ (uint32_t)b); }
static inline uint32_t pv_shr_u32(uint32_t a, uint32_t b) { if (b >= 32) return 0; return (uint32_t)(a >> b); }
static inline uint32_t pv_shl_w_u32(uint32_t a, uint32_t b) { if (b >= 32) return 0; return (uint32_t)((uint64_t)(uint32_t)a << b); }
static inline uint32_t pv_shl_p_u32(uint32_t a, uint32_t b) { if (b >= 32) return 0; return (uint32_t)((uint64_t)(uint32_t)a << b); }
static inline bool pv_shl_o_u32(uint32_t a, uint32_t b) { return a != 0 && (b >= 32 || pv_shr_u32(pv_shl_w_u32(a, b), b) != a); }
static inline uint32_t pv_shl_u32(uint32_t a, uint32_t b) { if (pv_shl_o_u32(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_u32(a, b); }
static inline uint32_t pv_count_u32(uint32_t b) { return b > 255 ? 255 : (uint32_t)b; }
static inline uint32_t pv_ones_u32(uint32_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x = (uint32_t)(x >> 1); } return n; }
static inline uint32_t pv_lz_u32(uint32_t x) { uint32_t n = 32; while (x) { n--; x = (uint32_t)(x >> 1); } return n; }
static inline uint32_t pv_tz_u32(uint32_t x) { if (!x) return 32; uint32_t n = 0; while (!(x & 1u)) { n++; x = (uint32_t)(x >> 1); } return n; }
static inline uint32_t pv_add_w_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a + (uint64_t)(uint32_t)b); }
static inline uint32_t pv_sub_w_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a - (uint64_t)(uint32_t)b); }
static inline uint32_t pv_mul_w_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a * (uint64_t)(uint32_t)b); }
static inline uint32_t pv_div_w_u32(uint32_t a, uint32_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint32_t)(a / b); }
static inline uint32_t pv_mod_w_u32(uint32_t a, uint32_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint32_t)(a % b); }
static inline uint32_t pv_add_p_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a + (uint64_t)(uint32_t)b); }
static inline uint32_t pv_sub_p_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a - (uint64_t)(uint32_t)b); }
static inline uint32_t pv_mul_p_u32(uint32_t a, uint32_t b) { return (uint32_t)((uint64_t)(uint32_t)a * (uint64_t)(uint32_t)b); }
static inline uint32_t pv_div_p_u32(uint32_t a, uint32_t b) { return (uint32_t)(a / b); }
static inline uint32_t pv_mod_p_u32(uint32_t a, uint32_t b) { return (uint32_t)(a % b); }
static inline uint32_t pv_not_u32(uint32_t a) { return (uint32_t)(~(uint32_t)a); }
static inline bool pv_add_o_i32(int32_t a, int32_t b) { return (b > 0 && a > INT32_MAX - b) || (b < 0 && a < INT32_MIN - b); }
static inline bool pv_sub_o_i32(int32_t a, int32_t b) { return (b < 0 && a > INT32_MAX + b) || (b > 0 && a < INT32_MIN + b); }
static inline bool pv_mul_o_i32(int32_t a, int32_t b) { uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); uint64_t limit = (uint64_t)INT32_MAX + (uint64_t)neg; return y && x > limit / y; }
static inline int32_t pv_add_i32(int32_t a, int32_t b) { if (pv_add_o_i32(a, b)) pv_abort("integer addition overflow"); return (int32_t)(a + b); }
static inline int32_t pv_sub_i32(int32_t a, int32_t b) { if (pv_sub_o_i32(a, b)) pv_abort("integer subtraction overflow"); return (int32_t)(a - b); }
static inline int32_t pv_mul_i32(int32_t a, int32_t b) { if (pv_mul_o_i32(a, b)) pv_abort("integer multiplication overflow"); uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); return pv_decode_i32((uint32_t)(neg ? UINT64_C(0) - x*y : x*y)); }
static inline int32_t pv_div_i32(int32_t a, int32_t b) { if (b == 0) pv_abort("integer division by zero"); if (a == INT32_MIN && b == -1) pv_abort("integer division overflow"); return (int32_t)(a / b); }
static inline int32_t pv_mod_i32(int32_t a, int32_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int32_t)(a % b); }
static inline int32_t pv_band_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint32_t)a & (uint32_t)b)); }
static inline int32_t pv_bor_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint32_t)a | (uint32_t)b)); }
static inline int32_t pv_bxor_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint32_t)a ^ (uint32_t)b)); }
static inline int32_t pv_shr_i32(int32_t a, uint32_t b) { if (b >= 32) return a < 0 ? -1 : 0; return a < 0 ? (int32_t)(-1 - (int32_t)((uint64_t)(-(a + 1)) >> b)) : (int32_t)((uint64_t)a >> b); }
static inline int32_t pv_shl_w_i32(int32_t a, uint32_t b) { if (b >= 32) return 0; return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a << b)); }
static inline int32_t pv_shl_p_i32(int32_t a, uint32_t b) { if (b >= 32) return 0; return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a << b)); }
static inline bool pv_shl_o_i32(int32_t a, uint32_t b) { return a != 0 && (b >= 32 || pv_shr_i32(pv_shl_w_i32(a, b), b) != a); }
static inline int32_t pv_shl_i32(int32_t a, uint32_t b) { if (pv_shl_o_i32(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_i32(a, b); }
static inline uint32_t pv_count_i32(int32_t b) { if (b < 0) pv_abort("negative shift count"); return b > 255 ? 255 : (uint32_t)b; }
static inline int32_t pv_add_w_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a + (uint64_t)(uint32_t)b)); }
static inline int32_t pv_sub_w_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a - (uint64_t)(uint32_t)b)); }
static inline int32_t pv_mul_w_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a * (uint64_t)(uint32_t)b)); }
static inline int32_t pv_div_w_i32(int32_t a, int32_t b) { if (b == 0) pv_abort("integer division by zero"); return a == INT32_MIN && b == -1 ? a : (int32_t)(a / b); }
static inline int32_t pv_mod_w_i32(int32_t a, int32_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int32_t)(a % b); }
static inline int32_t pv_add_p_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a + (uint64_t)(uint32_t)b)); }
static inline int32_t pv_sub_p_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a - (uint64_t)(uint32_t)b)); }
static inline int32_t pv_mul_p_i32(int32_t a, int32_t b) { return pv_decode_i32((uint32_t)((uint64_t)(uint32_t)a * (uint64_t)(uint32_t)b)); }
static inline int32_t pv_div_p_i32(int32_t a, int32_t b) { return (int32_t)(a / b); }
static inline int32_t pv_mod_p_i32(int32_t a, int32_t b) { return b == -1 ? 0 : (int32_t)(a % b); }
static inline int32_t pv_not_i32(int32_t a) { return pv_decode_i32((uint32_t)(~(uint32_t)a)); }
static inline bool pv_neg_o_i32(int32_t a) { return a == INT32_MIN; }
static inline int32_t pv_neg_i32(int32_t a) { if (pv_neg_o_i32(a)) pv_abort("integer negation overflow"); return (int32_t)-a; }
static inline int32_t pv_neg_w_i32(int32_t a) { return pv_decode_i32((uint32_t)(UINT64_C(0) - (uint64_t)(uint32_t)a)); }
static inline int32_t pv_neg_p_i32(int32_t a) { return pv_decode_i32((uint32_t)(UINT64_C(0) - (uint64_t)(uint32_t)a)); }
static inline bool pv_add_o_u64(uint64_t a, uint64_t b) { return (uint64_t)b > (uint64_t)UINT64_MAX - a; }
static inline bool pv_sub_o_u64(uint64_t a, uint64_t b) { return a < b; }
static inline bool pv_mul_o_u64(uint64_t a, uint64_t b) { return b && (uint64_t)a > (uint64_t)UINT64_MAX / b; }
static inline uint64_t pv_add_u64(uint64_t a, uint64_t b) { if (pv_add_o_u64(a, b)) pv_abort("integer addition overflow"); return (uint64_t)((uint64_t)a + b); }
static inline uint64_t pv_sub_u64(uint64_t a, uint64_t b) { if (pv_sub_o_u64(a, b)) pv_abort("integer subtraction overflow"); return (uint64_t)(a - b); }
static inline uint64_t pv_mul_u64(uint64_t a, uint64_t b) { if (pv_mul_o_u64(a, b)) pv_abort("integer multiplication overflow"); return (uint64_t)((uint64_t)a * b); }
static inline uint64_t pv_div_u64(uint64_t a, uint64_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint64_t)(a / b); }
static inline uint64_t pv_mod_u64(uint64_t a, uint64_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint64_t)(a % b); }
static inline uint64_t pv_band_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)a & (uint64_t)b); }
static inline uint64_t pv_bor_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)a | (uint64_t)b); }
static inline uint64_t pv_bxor_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)a ^ (uint64_t)b); }
static inline uint64_t pv_shr_u64(uint64_t a, uint32_t b) { if (b >= 64) return 0; return (uint64_t)(a >> b); }
static inline uint64_t pv_shl_w_u64(uint64_t a, uint32_t b) { if (b >= 64) return 0; return (uint64_t)((uint64_t)(uint64_t)a << b); }
static inline uint64_t pv_shl_p_u64(uint64_t a, uint32_t b) { if (b >= 64) return 0; return (uint64_t)((uint64_t)(uint64_t)a << b); }
static inline bool pv_shl_o_u64(uint64_t a, uint32_t b) { return a != 0 && (b >= 64 || pv_shr_u64(pv_shl_w_u64(a, b), b) != a); }
static inline uint64_t pv_shl_u64(uint64_t a, uint32_t b) { if (pv_shl_o_u64(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_u64(a, b); }
static inline uint32_t pv_count_u64(uint64_t b) { return b > 255 ? 255 : (uint32_t)b; }
static inline uint32_t pv_ones_u64(uint64_t x) { uint32_t n = 0; while (x) { n += (uint32_t)(x & 1u); x = (uint64_t)(x >> 1); } return n; }
static inline uint32_t pv_lz_u64(uint64_t x) { uint32_t n = 64; while (x) { n--; x = (uint64_t)(x >> 1); } return n; }
static inline uint32_t pv_tz_u64(uint64_t x) { if (!x) return 64; uint32_t n = 0; while (!(x & 1u)) { n++; x = (uint64_t)(x >> 1); } return n; }
static inline uint64_t pv_add_w_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a + (uint64_t)(uint64_t)b); }
static inline uint64_t pv_sub_w_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a - (uint64_t)(uint64_t)b); }
static inline uint64_t pv_mul_w_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a * (uint64_t)(uint64_t)b); }
static inline uint64_t pv_div_w_u64(uint64_t a, uint64_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint64_t)(a / b); }
static inline uint64_t pv_mod_w_u64(uint64_t a, uint64_t b) { if (b == 0) pv_abort("integer division by zero"); return (uint64_t)(a % b); }
static inline uint64_t pv_add_p_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a + (uint64_t)(uint64_t)b); }
static inline uint64_t pv_sub_p_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a - (uint64_t)(uint64_t)b); }
static inline uint64_t pv_mul_p_u64(uint64_t a, uint64_t b) { return (uint64_t)((uint64_t)(uint64_t)a * (uint64_t)(uint64_t)b); }
static inline uint64_t pv_div_p_u64(uint64_t a, uint64_t b) { return (uint64_t)(a / b); }
static inline uint64_t pv_mod_p_u64(uint64_t a, uint64_t b) { return (uint64_t)(a % b); }
static inline uint64_t pv_not_u64(uint64_t a) { return (uint64_t)(~(uint64_t)a); }
static inline bool pv_add_o_i64(int64_t a, int64_t b) { return (b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b); }
static inline bool pv_sub_o_i64(int64_t a, int64_t b) { return (b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b); }
static inline bool pv_mul_o_i64(int64_t a, int64_t b) { uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); uint64_t limit = (uint64_t)INT64_MAX + (uint64_t)neg; return y && x > limit / y; }
static inline int64_t pv_add_i64(int64_t a, int64_t b) { if (pv_add_o_i64(a, b)) pv_abort("integer addition overflow"); return (int64_t)(a + b); }
static inline int64_t pv_sub_i64(int64_t a, int64_t b) { if (pv_sub_o_i64(a, b)) pv_abort("integer subtraction overflow"); return (int64_t)(a - b); }
static inline int64_t pv_mul_i64(int64_t a, int64_t b) { if (pv_mul_o_i64(a, b)) pv_abort("integer multiplication overflow"); uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1 : (uint64_t)a; uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1 : (uint64_t)b; bool neg = (a < 0) != (b < 0); return pv_decode_i64((uint64_t)(neg ? UINT64_C(0) - x*y : x*y)); }
static inline int64_t pv_div_i64(int64_t a, int64_t b) { if (b == 0) pv_abort("integer division by zero"); if (a == INT64_MIN && b == -1) pv_abort("integer division overflow"); return (int64_t)(a / b); }
static inline int64_t pv_mod_i64(int64_t a, int64_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int64_t)(a % b); }
static inline int64_t pv_band_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)a & (uint64_t)b)); }
static inline int64_t pv_bor_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)a | (uint64_t)b)); }
static inline int64_t pv_bxor_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)a ^ (uint64_t)b)); }
static inline int64_t pv_shr_i64(int64_t a, uint32_t b) { if (b >= 64) return a < 0 ? -1 : 0; return a < 0 ? (int64_t)(-1 - (int64_t)((uint64_t)(-(a + 1)) >> b)) : (int64_t)((uint64_t)a >> b); }
static inline int64_t pv_shl_w_i64(int64_t a, uint32_t b) { if (b >= 64) return 0; return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a << b)); }
static inline int64_t pv_shl_p_i64(int64_t a, uint32_t b) { if (b >= 64) return 0; return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a << b)); }
static inline bool pv_shl_o_i64(int64_t a, uint32_t b) { return a != 0 && (b >= 64 || pv_shr_i64(pv_shl_w_i64(a, b), b) != a); }
static inline int64_t pv_shl_i64(int64_t a, uint32_t b) { if (pv_shl_o_i64(a, b)) pv_abort("integer shift overflow"); return pv_shl_w_i64(a, b); }
static inline uint32_t pv_count_i64(int64_t b) { if (b < 0) pv_abort("negative shift count"); return b > 255 ? 255 : (uint32_t)b; }
static inline int64_t pv_add_w_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a + (uint64_t)(uint64_t)b)); }
static inline int64_t pv_sub_w_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a - (uint64_t)(uint64_t)b)); }
static inline int64_t pv_mul_w_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a * (uint64_t)(uint64_t)b)); }
static inline int64_t pv_div_w_i64(int64_t a, int64_t b) { if (b == 0) pv_abort("integer division by zero"); return a == INT64_MIN && b == -1 ? a : (int64_t)(a / b); }
static inline int64_t pv_mod_w_i64(int64_t a, int64_t b) { if (b == 0) pv_abort("integer division by zero"); return b == -1 ? 0 : (int64_t)(a % b); }
static inline int64_t pv_add_p_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a + (uint64_t)(uint64_t)b)); }
static inline int64_t pv_sub_p_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a - (uint64_t)(uint64_t)b)); }
static inline int64_t pv_mul_p_i64(int64_t a, int64_t b) { return pv_decode_i64((uint64_t)((uint64_t)(uint64_t)a * (uint64_t)(uint64_t)b)); }
static inline int64_t pv_div_p_i64(int64_t a, int64_t b) { return (int64_t)(a / b); }
static inline int64_t pv_mod_p_i64(int64_t a, int64_t b) { return b == -1 ? 0 : (int64_t)(a % b); }
static inline int64_t pv_not_i64(int64_t a) { return pv_decode_i64((uint64_t)(~(uint64_t)a)); }
static inline bool pv_neg_o_i64(int64_t a) { return a == INT64_MIN; }
static inline int64_t pv_neg_i64(int64_t a) { if (pv_neg_o_i64(a)) pv_abort("integer negation overflow"); return (int64_t)-a; }
static inline int64_t pv_neg_w_i64(int64_t a) { return pv_decode_i64((uint64_t)(UINT64_C(0) - (uint64_t)(uint64_t)a)); }
static inline int64_t pv_neg_p_i64(int64_t a) { return pv_decode_i64((uint64_t)(UINT64_C(0) - (uint64_t)(uint64_t)a)); }
#if !defined(__clang__) && !defined(__GNUC__)
# error Proverb atomics need a compiler with the __atomic builtins
#elif defined(__x86_64__) || defined(__i386__)
# define PV_READ_FIRST(v) ((void)(v), __atomic_signal_fence(__ATOMIC_ACQUIRE))
#elif defined(__aarch64__)
# define PV_READ_FIRST(v) __asm__ __volatile__("cbnz %x0, 1f\n1:" : : "r"((uint64_t)(v)) : "memory")
#elif defined(__riscv) && __riscv_xlen == 64
# define PV_READ_FIRST(v) __asm__ __volatile__("bnez %0, 1f\n1:" : : "r"((uint64_t)(v)) : "memory")
#endif
#ifdef PV_READ_FIRST
# define PV_RELAXED __ATOMIC_RELAXED
# define PV_RELEASE __ATOMIC_RELEASE
#else
# define PV_READ_FIRST(v) ((void)0)
# define PV_RELAXED __ATOMIC_ACQUIRE
# define PV_RELEASE __ATOMIC_ACQ_REL
#endif
static PV_THREAD_LOCAL unsigned char *pv_slot_base;
static PV_THREAD_LOCAL uint64_t pv_slot_top;
static inline uint64_t pv_slot_mark(void) {
  if (!pv_slot_base && !(pv_slot_base = malloc(8388608))) pv_abort("allocation failed");
  return pv_slot_top;
}
static inline void *pv_slot(uint64_t size, uint64_t align) {
  uint64_t base = (uintptr_t)pv_slot_base;
  uint64_t at = ((base + pv_slot_top + align - 1) & ~(align - 1)) - base;
  if (at > 8388608 || size > 8388608 - at) pv_abort("slot stack overflow");
  pv_slot_top = at + size;
  return pv_slot_base + at;
}
#include <limits.h>
_Static_assert(CHAR_BIT == 8, "Proverb requires 8-bit bytes");
_Static_assert(sizeof(void *) * CHAR_BIT == 64, "Proverb target pointer width mismatch");
#if !defined(__BYTE_ORDER__) || !defined(__ORDER_LITTLE_ENDIAN__)
#error Proverb requires target byte order information
#elif __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error Proverb target byte order mismatch
#endif
typedef struct pv_s0 pv_s0;
typedef struct pv_s3 pv_s3;
typedef struct pv_s4 pv_s4;
typedef struct pv_s5 pv_s5;
typedef struct pv_s6 pv_s6;
typedef struct pv_s8 pv_s8;
typedef struct pv_s9 pv_s9;
typedef struct pv_e0 pv_e0;
typedef uint32_t pv_t0;
typedef bool pv_t1;
typedef void pv_t2;
typedef uint32_t pv_t3;
typedef uint8_t pv_t4;
typedef int8_t pv_t5;
typedef uint16_t pv_t6;
typedef int16_t pv_t7;
typedef int32_t pv_t8;
typedef uint64_t pv_t9;
typedef int64_t pv_t10;
typedef pv_s0 pv_t11;
typedef struct pv_a12 pv_t12;
typedef pv_t12 * pv_t13;
typedef pv_t13 * pv_t14;
typedef void pv_t15;
typedef pv_e0 pv_t16;
typedef void pv_t17;
typedef pv_s3 pv_t18;
typedef pv_t4 * pv_t19;
typedef pv_t2 (*pv_t20)(pv_t19, pv_t19);
typedef pv_t18 * pv_t21;
typedef pv_s4 pv_t22;
typedef pv_t22 * pv_t23;
typedef pv_s5 pv_t24;
typedef pv_t24 * pv_t25;
typedef pv_s6 pv_t26;
typedef pv_t26 * pv_t27;
typedef pv_t11 * pv_t28;
typedef void pv_t29;
typedef pv_t19 * pv_t30;
typedef pv_s8 pv_t31;
typedef pv_s9 pv_t32;
struct pv_s0 {
  pv_t14 f0;
};
struct pv_a12 { pv_t0 *data; uint64_t len; };
struct pv_e0 {
  union {
    struct {
      pv_t11 f0;
    } v0;
  } payload;
};
struct pv_s3 {
  pv_t9 f0;
  pv_t9 f1;
  pv_t20 f2;
  pv_t1 f3;
};
struct pv_s4 {
  pv_t9 f0;
  pv_t9 f1;
  pv_t20 f2;
  pv_t1 f3;
  pv_t19 f4;
  pv_t19 f5;
};
struct pv_s5 {
  pv_t19 f0;
  pv_t19 f1;
};
struct pv_s6 {
  pv_t19 f0;
  pv_t19 f1;
};
struct pv_s8 {
  pv_t19 f0;
};
struct pv_s9 {
  pv_t13 f0;
};
_Static_assert(sizeof(pv_t0) == 4 && _Alignof(pv_t0) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t1) == 1 && _Alignof(pv_t1) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t3) == 4 && _Alignof(pv_t3) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t4) == 1 && _Alignof(pv_t4) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t5) == 1 && _Alignof(pv_t5) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t6) == 2 && _Alignof(pv_t6) == 2, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t7) == 2 && _Alignof(pv_t7) == 2, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t8) == 4 && _Alignof(pv_t8) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t9) == 8 && _Alignof(pv_t9) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t10) == 8 && _Alignof(pv_t10) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t11) == 8 && _Alignof(pv_t11) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t12) == 16 && _Alignof(pv_t12) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t13) == 8 && _Alignof(pv_t13) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t14) == 8 && _Alignof(pv_t14) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t16) == 8 && _Alignof(pv_t16) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t18) == 32 && _Alignof(pv_t18) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t19) == 8 && _Alignof(pv_t19) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t20) == 8 && _Alignof(pv_t20) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t21) == 8 && _Alignof(pv_t21) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t22) == 48 && _Alignof(pv_t22) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t23) == 8 && _Alignof(pv_t23) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t24) == 16 && _Alignof(pv_t24) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t25) == 8 && _Alignof(pv_t25) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t26) == 16 && _Alignof(pv_t26) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t27) == 8 && _Alignof(pv_t27) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t28) == 8 && _Alignof(pv_t28) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t30) == 8 && _Alignof(pv_t30) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t31) == 8 && _Alignof(pv_t31) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t32) == 8 && _Alignof(pv_t32) == 8, "Proverb layout rule mismatch");
static inline pv_t2 pv_f0(pv_t11 * pv_l0);
static inline pv_t0 pv_f1(pv_t16 pv_l0);
static inline pv_t0 pv_f2(void);
static inline pv_t0 pv_f3(void);
static inline pv_t13 pv_f4(pv_t11 * pv_l0);
static inline pv_t2 pv_f5(pv_t19 pv_l0, pv_t23 pv_l1, pv_t25 pv_l2, pv_t27 pv_l3, pv_t19 pv_l4, pv_t19 pv_l6);
static inline pv_t2 pv_f6(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t13 pv_f7(pv_t14 pv_l0);
static inline pv_t2 pv_f8(pv_t19 pv_l0, pv_t23 pv_l1, pv_t25 pv_l2, pv_t27 pv_l3, pv_t19 pv_l4, pv_t19 pv_l5, pv_t19 pv_l6);
static inline pv_t2 pv_f9(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t9 pv_f10(pv_t19 pv_l0);
static inline pv_t2 pv_f11(void);
static inline pv_t2 pv_f12(pv_t31 pv_l1);
static inline pv_t2 pv_f13(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t2 pv_f14(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2);
static inline pv_t2 pv_f15(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t2 pv_f16(void);
static inline pv_t2 pv_f17(pv_t31 pv_l0);
static inline pv_t2 pv_f18(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2);
static inline pv_t2 pv_f19(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2);
static inline pv_t2 pv_f20(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t2 pv_f21(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t2 pv_f22(pv_t19 pv_l0, pv_t19 pv_l1);
static inline pv_t2 pv_f23(void);
static inline pv_t2 pv_f24(void);
static inline pv_t2 pv_f25(pv_t19 pv_l0, pv_t19 pv_l1);
static const pv_t18 pv_static0;
static const pv_t22 pv_static1;
static const pv_t24 pv_static2;
static const pv_t26 pv_static3;
static const pv_t18 pv_static0 = { .f0 = ((uint64_t)sizeof(pv_t13)), .f1 = ((uint64_t)_Alignof(pv_t13)), .f2 = ((pv_t20)&pv_f6), .f3 = true };
static const pv_t22 pv_static1 = { .f0 = UINT64_C(0), .f1 = UINT64_C(1), .f2 = ((pv_t20)&pv_f6), .f3 = false, .f4 = ((pv_t19)&pv_static1), .f5 = ((pv_t19)&pv_static1) };
static const pv_t24 pv_static2 = { .f0 = ((pv_t19)&pv_static2), .f1 = ((pv_t19)&pv_static2) };
static const pv_t26 pv_static3 = { .f0 = ((pv_t19)&pv_static3), .f1 = ((pv_t19)&pv_static3) };
static inline pv_t2 pv_f0(pv_t11 * pv_l0) {
  (void)sizeof(pv_l0);
  pv_t13 pv_l1;
  (void)sizeof(pv_l1);
  pv_l1 = pv_f4(&((*pv_l0)));
  return;
  pv_abort("core function reached its end");
}
static inline pv_t0 pv_f1(pv_t16 pv_l0) {
  (void)sizeof(pv_l0);
  pv_t0 pv_l2;
  (void)sizeof(pv_l2);
  pv_t11 pv_l3;
  (void)sizeof(pv_l3);
  pv_t11 pv_l4;
  (void)sizeof(pv_l4);
  pv_t13 pv_l6;
  (void)sizeof(pv_l6);
  pv_t21 pv_l7;
  (void)sizeof(pv_l7);
  pv_t19 pv_l8;
  (void)sizeof(pv_l8);
  pv_t23 pv_l9;
  (void)sizeof(pv_l9);
  pv_t25 pv_l10;
  (void)sizeof(pv_l10);
  pv_t27 pv_l11;
  (void)sizeof(pv_l11);
  pv_t11 pv_l12;
  (void)sizeof(pv_l12);
  pv_t28 pv_l13;
  (void)sizeof(pv_l13);
  pv_t19 pv_l14;
  (void)sizeof(pv_l14);
  pv_t13 pv_l15;
  (void)sizeof(pv_l15);
  pv_t14 pv_l16;
  (void)sizeof(pv_l16);
  pv_t19 pv_l17;
  (void)sizeof(pv_l17);
  pv_continue0:;
  {
    pv_t16 pv_case0 = pv_l0;
    switch (((pv_case0).payload.v0.f0.f0) == NULL ? 1 : 0) {
      case 0:
        pv_l3 = pv_case0.payload.v0.f0;
        pv_l4 = pv_l3;
        pv_f0(&(pv_l4));
        pv_l7 = ((pv_t18 *)&(pv_static0));
        pv_l8 = ((pv_t19)(pv_l7));
        pv_l9 = ((pv_t22 *)&(pv_static1));
        pv_l10 = ((pv_t24 *)&(pv_static2));
        pv_l11 = ((pv_t26 *)&(pv_static3));
        pv_l12 = pv_l4;
        pv_l13 = &(pv_l12);
        pv_l14 = ((pv_t19)(pv_l13));
        pv_l16 = &(pv_l15);
        pv_l17 = ((pv_t19)(pv_l16));
        pv_f5(pv_l8, pv_l9, pv_l10, pv_l11, pv_l14, pv_l17);
        pv_l6 = pv_l15;
        pv_l2 = UINT32_C(1);
        goto pv_break0;
        break;
      case 1:
        pv_l2 = UINT32_C(42);
        goto pv_break0;
        break;
      default: pv_abort("invalid enum tag");
    }
  }
  goto pv_continue0;
  pv_break0:;
  return pv_l2;
  pv_abort("core function reached its end");
}
static inline pv_t0 pv_f2(void) {
  pv_t0 pv_l1;
  (void)sizeof(pv_l1);
  pv_t16 pv_l2;
  (void)sizeof(pv_l2);
  pv_l2 = (pv_e0){0};
  pv_l1 = pv_f1(pv_l2);
  return pv_l1;
  pv_abort("core function reached its end");
}
static inline pv_t0 pv_f3(void) {
  pv_t0 pv_l1;
  (void)sizeof(pv_l1);
  pv_l1 = pv_f2();
  return pv_l1;
  pv_abort("core function reached its end");
}
static inline pv_t13 pv_f4(pv_t11 * pv_l0) {
  (void)sizeof(pv_l0);
  pv_t13 pv_l2;
  (void)sizeof(pv_l2);
  pv_t14 pv_l3;
  (void)sizeof(pv_l3);
  pv_l3 = (*pv_l0).f0;
  pv_l2 = pv_f7(pv_l3);
  return pv_l2;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f5(pv_t19 pv_l0, pv_t23 pv_l1, pv_t25 pv_l2, pv_t27 pv_l3, pv_t19 pv_l4, pv_t19 pv_l6) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  (void)sizeof(pv_l2);
  (void)sizeof(pv_l3);
  (void)sizeof(pv_l4);
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t21 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t19 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t1 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t9 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t1 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t9 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t1 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t9 pv_l40;
  (void)sizeof(pv_l40);
  pv_t9 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t9 pv_l44;
  (void)sizeof(pv_l44);
  pv_t9 pv_l45;
  (void)sizeof(pv_l45);
  pv_t9 pv_l46;
  (void)sizeof(pv_l46);
  pv_t1 pv_l47;
  (void)sizeof(pv_l47);
  pv_t9 pv_l48;
  (void)sizeof(pv_l48);
  pv_t9 pv_l49;
  (void)sizeof(pv_l49);
  pv_t9 pv_l50;
  (void)sizeof(pv_l50);
  pv_t9 pv_l51;
  (void)sizeof(pv_l51);
  pv_t19 pv_l52;
  (void)sizeof(pv_l52);
  pv_t19 pv_l53;
  (void)sizeof(pv_l53);
  pv_t19 pv_l54;
  (void)sizeof(pv_l54);
  pv_t9 pv_l55;
  (void)sizeof(pv_l55);
  pv_t9 pv_l56;
  (void)sizeof(pv_l56);
  pv_t9 pv_l57;
  (void)sizeof(pv_l57);
  pv_t9 pv_l58;
  (void)sizeof(pv_l58);
  pv_t9 pv_l59;
  (void)sizeof(pv_l59);
  pv_t9 pv_l60;
  (void)sizeof(pv_l60);
  pv_t1 pv_l61;
  (void)sizeof(pv_l61);
  pv_t9 pv_l62;
  (void)sizeof(pv_l62);
  pv_t9 pv_l63;
  (void)sizeof(pv_l63);
  pv_t9 pv_l64;
  (void)sizeof(pv_l64);
  pv_t9 pv_l65;
  (void)sizeof(pv_l65);
  pv_t9 pv_l66;
  (void)sizeof(pv_l66);
  pv_t9 pv_l67;
  (void)sizeof(pv_l67);
  pv_t1 pv_l68;
  (void)sizeof(pv_l68);
  pv_t9 pv_l69;
  (void)sizeof(pv_l69);
  pv_t9 pv_l70;
  (void)sizeof(pv_l70);
  pv_t9 pv_l71;
  (void)sizeof(pv_l71);
  pv_t9 pv_l72;
  (void)sizeof(pv_l72);
  pv_t9 pv_l73;
  (void)sizeof(pv_l73);
  pv_t9 pv_l74;
  (void)sizeof(pv_l74);
  pv_t9 pv_l75;
  (void)sizeof(pv_l75);
  pv_t9 pv_l76;
  (void)sizeof(pv_l76);
  pv_t9 pv_l77;
  (void)sizeof(pv_l77);
  pv_t9 pv_l78;
  (void)sizeof(pv_l78);
  pv_t1 pv_l79;
  (void)sizeof(pv_l79);
  pv_t9 pv_l80;
  (void)sizeof(pv_l80);
  pv_t9 pv_l81;
  (void)sizeof(pv_l81);
  pv_t9 pv_l82;
  (void)sizeof(pv_l82);
  pv_t9 pv_l83;
  (void)sizeof(pv_l83);
  pv_t9 pv_l84;
  (void)sizeof(pv_l84);
  pv_t9 pv_l85;
  (void)sizeof(pv_l85);
  pv_t9 pv_l86;
  (void)sizeof(pv_l86);
  pv_t9 pv_l87;
  (void)sizeof(pv_l87);
  pv_t9 pv_l88;
  (void)sizeof(pv_l88);
  pv_t9 pv_l89;
  (void)sizeof(pv_l89);
  pv_t1 pv_l90;
  (void)sizeof(pv_l90);
  pv_t9 pv_l91;
  (void)sizeof(pv_l91);
  pv_t9 pv_l92;
  (void)sizeof(pv_l92);
  pv_t9 pv_l93;
  (void)sizeof(pv_l93);
  pv_t9 pv_l94;
  (void)sizeof(pv_l94);
  pv_t9 pv_l95;
  (void)sizeof(pv_l95);
  pv_t9 pv_l96;
  (void)sizeof(pv_l96);
  pv_t9 pv_l97;
  (void)sizeof(pv_l97);
  pv_t9 pv_l98;
  (void)sizeof(pv_l98);
  pv_t9 pv_l99;
  (void)sizeof(pv_l99);
  pv_t9 pv_l100;
  (void)sizeof(pv_l100);
  pv_t1 pv_l101;
  (void)sizeof(pv_l101);
  pv_t9 pv_l102;
  (void)sizeof(pv_l102);
  pv_t9 pv_l103;
  (void)sizeof(pv_l103);
  pv_t9 pv_l104;
  (void)sizeof(pv_l104);
  pv_t9 pv_l105;
  (void)sizeof(pv_l105);
  pv_t19 pv_l106;
  (void)sizeof(pv_l106);
  pv_t19 pv_l108;
  (void)sizeof(pv_l108);
  pv_t19 pv_l109;
  (void)sizeof(pv_l109);
  pv_t19 pv_l110;
  (void)sizeof(pv_l110);
  pv_t19 pv_l111;
  (void)sizeof(pv_l111);
  pv_t1 pv_l113;
  (void)sizeof(pv_l113);
  pv_t9 pv_l114;
  (void)sizeof(pv_l114);
  pv_t19 pv_l115;
  (void)sizeof(pv_l115);
  pv_t19 pv_l117;
  (void)sizeof(pv_l117);
  pv_t30 pv_l118;
  (void)sizeof(pv_l118);
  pv_t19 pv_l119;
  (void)sizeof(pv_l119);
  pv_t31 pv_l120;
  (void)sizeof(pv_l120);
  pv_l7 = pv_slot_mark();
  pv_l8 = ((pv_t21)(pv_l0));
  pv_l9 = (*(pv_l8)).f0;
  pv_l10 = (*(pv_l8)).f1;
  pv_l11 = pv_slot(((uint64_t)sizeof(pv_t19)), ((uint64_t)_Alignof(pv_t19)));
  pv_l12 = pv_add_u64(UINT64_C(0), ((uint64_t)_Alignof(pv_t19)));
  pv_l13 = pv_sub_w_u64(pv_l12, UINT64_C(1));
  pv_l14 = pv_sub_w_u64(UINT64_C(0), ((uint64_t)_Alignof(pv_t19)));
  pv_l15 = (pv_l13 & pv_l14);
  pv_l16 = pv_add_u64(pv_l15, ((uint64_t)sizeof(pv_t19)));
  pv_l18 = (UINT64_C(1) < ((uint64_t)_Alignof(pv_t19)));
  if (pv_l18) {
    pv_l17 = ((uint64_t)_Alignof(pv_t19));
  } else {
    pv_l17 = UINT64_C(1);
  }
  pv_l19 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l20 = pv_sub_w_u64(pv_l19, UINT64_C(1));
  pv_l21 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l22 = (pv_l20 & pv_l21);
  pv_l23 = pv_add_u64(pv_l22, UINT64_C(0));
  pv_l25 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l25) {
    pv_l24 = UINT64_C(1);
  } else {
    pv_l24 = UINT64_C(1);
  }
  pv_l26 = pv_add_u64(pv_l23, pv_l24);
  pv_l27 = pv_sub_w_u64(pv_l26, UINT64_C(1));
  pv_l28 = pv_sub_w_u64(UINT64_C(0), pv_l24);
  pv_l29 = (pv_l27 & pv_l28);
  pv_l30 = pv_add_u64(UINT64_C(0), pv_l24);
  pv_l31 = pv_sub_w_u64(pv_l30, UINT64_C(1));
  pv_l32 = pv_sub_w_u64(UINT64_C(0), pv_l24);
  pv_l33 = (pv_l31 & pv_l32);
  pv_l34 = pv_add_u64(pv_l33, pv_l29);
  pv_l36 = (UINT64_C(1) < pv_l24);
  if (pv_l36) {
    pv_l35 = pv_l24;
  } else {
    pv_l35 = UINT64_C(1);
  }
  pv_l37 = pv_add_u64(pv_l34, pv_l35);
  pv_l38 = pv_sub_w_u64(pv_l37, UINT64_C(1));
  pv_l39 = pv_sub_w_u64(UINT64_C(0), pv_l35);
  pv_l40 = (pv_l38 & pv_l39);
  pv_l41 = pv_add_u64(pv_l16, pv_l35);
  pv_l42 = pv_sub_w_u64(pv_l41, UINT64_C(1));
  pv_l43 = pv_sub_w_u64(UINT64_C(0), pv_l35);
  pv_l44 = (pv_l42 & pv_l43);
  pv_l45 = pv_add_u64(pv_l44, pv_l40);
  pv_l47 = (pv_l17 < pv_l35);
  if (pv_l47) {
    pv_l46 = pv_l35;
  } else {
    pv_l46 = pv_l17;
  }
  pv_l48 = pv_add_u64(pv_l45, pv_l46);
  pv_l49 = pv_sub_w_u64(pv_l48, UINT64_C(1));
  pv_l50 = pv_sub_w_u64(UINT64_C(0), pv_l46);
  pv_l51 = (pv_l49 & pv_l50);
  pv_l53 = pv_slot(pv_l40, pv_l35);
  pv_l55 = pv_add_u64(UINT64_C(0), pv_l10);
  pv_l56 = pv_sub_w_u64(pv_l55, UINT64_C(1));
  pv_l57 = pv_sub_w_u64(UINT64_C(0), pv_l10);
  pv_l58 = (pv_l56 & pv_l57);
  pv_l59 = pv_add_u64(pv_l58, pv_l9);
  pv_l61 = (UINT64_C(1) < pv_l10);
  if (pv_l61) {
    pv_l60 = pv_l10;
  } else {
    pv_l60 = UINT64_C(1);
  }
  pv_l62 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l63 = pv_sub_w_u64(pv_l62, UINT64_C(1));
  pv_l64 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l65 = (pv_l63 & pv_l64);
  pv_l66 = pv_add_u64(pv_l65, UINT64_C(0));
  pv_l68 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l68) {
    pv_l67 = UINT64_C(1);
  } else {
    pv_l67 = UINT64_C(1);
  }
  pv_l69 = pv_add_u64(pv_l66, pv_l67);
  pv_l70 = pv_sub_w_u64(pv_l69, UINT64_C(1));
  pv_l71 = pv_sub_w_u64(UINT64_C(0), pv_l67);
  pv_l72 = (pv_l70 & pv_l71);
  pv_l73 = pv_add_u64(UINT64_C(0), pv_l67);
  pv_l74 = pv_sub_w_u64(pv_l73, UINT64_C(1));
  pv_l75 = pv_sub_w_u64(UINT64_C(0), pv_l67);
  pv_l76 = (pv_l74 & pv_l75);
  pv_l77 = pv_add_u64(pv_l76, pv_l72);
  pv_l79 = (UINT64_C(1) < pv_l67);
  if (pv_l79) {
    pv_l78 = pv_l67;
  } else {
    pv_l78 = UINT64_C(1);
  }
  pv_l80 = pv_add_u64(pv_l77, pv_l78);
  pv_l81 = pv_sub_w_u64(pv_l80, UINT64_C(1));
  pv_l82 = pv_sub_w_u64(UINT64_C(0), pv_l78);
  pv_l83 = (pv_l81 & pv_l82);
  pv_l84 = pv_add_u64(UINT64_C(0), pv_l78);
  pv_l85 = pv_sub_w_u64(pv_l84, UINT64_C(1));
  pv_l86 = pv_sub_w_u64(UINT64_C(0), pv_l78);
  pv_l87 = (pv_l85 & pv_l86);
  pv_l88 = pv_add_u64(pv_l87, pv_l83);
  pv_l90 = (UINT64_C(1) < pv_l78);
  if (pv_l90) {
    pv_l89 = pv_l78;
  } else {
    pv_l89 = UINT64_C(1);
  }
  pv_l91 = pv_add_u64(pv_l88, pv_l89);
  pv_l92 = pv_sub_w_u64(pv_l91, UINT64_C(1));
  pv_l93 = pv_sub_w_u64(UINT64_C(0), pv_l89);
  pv_l94 = (pv_l92 & pv_l93);
  pv_l95 = pv_add_u64(pv_l59, pv_l89);
  pv_l96 = pv_sub_w_u64(pv_l95, UINT64_C(1));
  pv_l97 = pv_sub_w_u64(UINT64_C(0), pv_l89);
  pv_l98 = (pv_l96 & pv_l97);
  pv_l99 = pv_add_u64(pv_l98, pv_l94);
  pv_l101 = (pv_l60 < pv_l89);
  if (pv_l101) {
    pv_l100 = pv_l89;
  } else {
    pv_l100 = pv_l60;
  }
  pv_l102 = pv_add_u64(pv_l99, pv_l100);
  pv_l103 = pv_sub_w_u64(pv_l102, UINT64_C(1));
  pv_l104 = pv_sub_w_u64(UINT64_C(0), pv_l100);
  pv_l105 = (pv_l103 & pv_l104);
  pv_l106 = pv_slot(pv_l105, pv_l100);
  pv_l108 = pv_slot(pv_l9, pv_l10);
  pv_l110 = pv_slot(pv_l94, pv_l89);
  pv_l115 = pv_slot(pv_l9, pv_l10);
  pv_l52 = ((pv_l15) == 0 ? (void *)(pv_l4) : (void *)((unsigned char *)(pv_l4) + (pv_l15)));
  if ((((uint64_t)sizeof(pv_t19))) != 0) memcpy(pv_l11, pv_l52, (size_t)(((uint64_t)sizeof(pv_t19))));
  pv_l54 = ((pv_l44) == 0 ? (void *)(pv_l4) : (void *)((unsigned char *)(pv_l4) + (pv_l44)));
  if ((pv_l40) != 0) memcpy(pv_l53, pv_l54, (size_t)(pv_l40));
  pv_f8(pv_l0, pv_l1, pv_l2, pv_l3, pv_l11, pv_l53, pv_l106);
  pv_l109 = ((pv_l58) == 0 ? (void *)(pv_l106) : (void *)((unsigned char *)(pv_l106) + (pv_l58)));
  if ((pv_l9) != 0) memcpy(pv_l108, pv_l109, (size_t)(pv_l9));
  pv_l111 = ((pv_l98) == 0 ? (void *)(pv_l106) : (void *)((unsigned char *)(pv_l106) + (pv_l98)));
  if ((pv_l94) != 0) memcpy(pv_l110, pv_l111, (size_t)(pv_l94));
  pv_f9(pv_l0, pv_l110);
  pv_l114 = pv_f10(pv_l0);
  pv_l113 = (pv_l114 == UINT64_C(0));
  pv_continue0:;
  if (pv_l113) {
    pv_f11();
    goto pv_break0;
  } else {
    pv_l118 = ((pv_t30)(pv_l11));
    pv_l119 = (*(pv_l118));
    pv_l117 = ((pv_t19)(pv_l119));
    pv_l120 = (pv_s8){.f0 = pv_l117};
    pv_f12(pv_l120);
    goto pv_break0;
  }
  goto pv_continue0;
  pv_break0:;
  if ((pv_l9) != 0) memcpy(pv_l115, pv_l108, (size_t)(pv_l9));
  if ((pv_l9) != 0) memcpy(pv_l6, pv_l115, (size_t)(pv_l9));
  pv_slot_top = pv_l7;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f6(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  return;
  pv_abort("core function reached its end");
}
static inline pv_t13 pv_f7(pv_t14 pv_l0) {
  (void)sizeof(pv_l0);
  pv_t14 pv_l2;
  (void)sizeof(pv_l2);
  pv_t32 pv_l4;
  (void)sizeof(pv_l4);
  pv_t13 pv_l5;
  (void)sizeof(pv_l5);
  pv_t32 pv_l6;
  (void)sizeof(pv_l6);
  pv_t13 pv_l7;
  (void)sizeof(pv_l7);
  pv_l2 = pv_l0;
  pv_l5 = __atomic_load_n(&((*(pv_l2))), __ATOMIC_ACQUIRE);
  pv_l4 = (pv_s9){.f0 = pv_l5};
  pv_l6 = pv_l4;
  pv_l7 = pv_l6.f0;
  return pv_l7;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f8(pv_t19 pv_l0, pv_t23 pv_l1, pv_t25 pv_l2, pv_t27 pv_l3, pv_t19 pv_l4, pv_t19 pv_l5, pv_t19 pv_l6) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  (void)sizeof(pv_l2);
  (void)sizeof(pv_l3);
  (void)sizeof(pv_l4);
  (void)sizeof(pv_l5);
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t21 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t1 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t19 pv_l22;
  (void)sizeof(pv_l22);
  pv_t30 pv_l23;
  (void)sizeof(pv_l23);
  pv_t19 pv_l24;
  (void)sizeof(pv_l24);
  pv_t19 pv_l26;
  (void)sizeof(pv_l26);
  pv_t19 pv_l27;
  (void)sizeof(pv_l27);
  pv_t9 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t1 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t9 pv_l40;
  (void)sizeof(pv_l40);
  pv_t9 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t9 pv_l44;
  (void)sizeof(pv_l44);
  pv_t1 pv_l45;
  (void)sizeof(pv_l45);
  pv_t9 pv_l46;
  (void)sizeof(pv_l46);
  pv_t9 pv_l47;
  (void)sizeof(pv_l47);
  pv_t9 pv_l48;
  (void)sizeof(pv_l48);
  pv_t9 pv_l49;
  (void)sizeof(pv_l49);
  pv_t9 pv_l50;
  (void)sizeof(pv_l50);
  pv_t9 pv_l51;
  (void)sizeof(pv_l51);
  pv_t9 pv_l52;
  (void)sizeof(pv_l52);
  pv_t9 pv_l53;
  (void)sizeof(pv_l53);
  pv_t9 pv_l54;
  (void)sizeof(pv_l54);
  pv_t9 pv_l55;
  (void)sizeof(pv_l55);
  pv_t1 pv_l56;
  (void)sizeof(pv_l56);
  pv_t9 pv_l57;
  (void)sizeof(pv_l57);
  pv_t9 pv_l58;
  (void)sizeof(pv_l58);
  pv_t9 pv_l59;
  (void)sizeof(pv_l59);
  pv_t9 pv_l60;
  (void)sizeof(pv_l60);
  pv_t19 pv_l61;
  (void)sizeof(pv_l61);
  pv_t9 pv_l63;
  (void)sizeof(pv_l63);
  pv_t9 pv_l64;
  (void)sizeof(pv_l64);
  pv_t9 pv_l65;
  (void)sizeof(pv_l65);
  pv_t9 pv_l66;
  (void)sizeof(pv_l66);
  pv_t9 pv_l67;
  (void)sizeof(pv_l67);
  pv_t9 pv_l68;
  (void)sizeof(pv_l68);
  pv_t1 pv_l69;
  (void)sizeof(pv_l69);
  pv_t9 pv_l70;
  (void)sizeof(pv_l70);
  pv_t9 pv_l71;
  (void)sizeof(pv_l71);
  pv_t9 pv_l72;
  (void)sizeof(pv_l72);
  pv_t9 pv_l73;
  (void)sizeof(pv_l73);
  pv_t9 pv_l74;
  (void)sizeof(pv_l74);
  pv_t9 pv_l75;
  (void)sizeof(pv_l75);
  pv_t1 pv_l76;
  (void)sizeof(pv_l76);
  pv_t9 pv_l77;
  (void)sizeof(pv_l77);
  pv_t9 pv_l78;
  (void)sizeof(pv_l78);
  pv_t9 pv_l79;
  (void)sizeof(pv_l79);
  pv_t9 pv_l80;
  (void)sizeof(pv_l80);
  pv_t19 pv_l81;
  (void)sizeof(pv_l81);
  pv_t19 pv_l82;
  (void)sizeof(pv_l82);
  pv_t19 pv_l83;
  (void)sizeof(pv_l83);
  pv_l7 = pv_slot_mark();
  pv_l8 = ((pv_t21)(pv_l0));
  pv_l9 = (*(pv_l8)).f0;
  pv_l10 = (*(pv_l8)).f1;
  pv_l11 = pv_add_u64(UINT64_C(0), pv_l10);
  pv_l12 = pv_sub_w_u64(pv_l11, UINT64_C(1));
  pv_l13 = pv_sub_w_u64(UINT64_C(0), pv_l10);
  pv_l14 = (pv_l12 & pv_l13);
  pv_l15 = pv_add_u64(pv_l14, pv_l9);
  pv_l17 = (UINT64_C(1) < pv_l10);
  if (pv_l17) {
    pv_l16 = pv_l10;
  } else {
    pv_l16 = UINT64_C(1);
  }
  pv_l18 = pv_add_u64(pv_l15, pv_l16);
  pv_l19 = pv_sub_w_u64(pv_l18, UINT64_C(1));
  pv_l20 = pv_sub_w_u64(UINT64_C(0), pv_l16);
  pv_l21 = (pv_l19 & pv_l20);
  pv_l22 = pv_slot(pv_l21, pv_l16);
  pv_l26 = pv_slot(pv_l9, pv_l10);
  pv_l28 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l29 = pv_sub_w_u64(pv_l28, UINT64_C(1));
  pv_l30 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l31 = (pv_l29 & pv_l30);
  pv_l32 = pv_add_u64(pv_l31, UINT64_C(0));
  pv_l34 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l34) {
    pv_l33 = UINT64_C(1);
  } else {
    pv_l33 = UINT64_C(1);
  }
  pv_l35 = pv_add_u64(pv_l32, pv_l33);
  pv_l36 = pv_sub_w_u64(pv_l35, UINT64_C(1));
  pv_l37 = pv_sub_w_u64(UINT64_C(0), pv_l33);
  pv_l38 = (pv_l36 & pv_l37);
  pv_l39 = pv_add_u64(UINT64_C(0), pv_l33);
  pv_l40 = pv_sub_w_u64(pv_l39, UINT64_C(1));
  pv_l41 = pv_sub_w_u64(UINT64_C(0), pv_l33);
  pv_l42 = (pv_l40 & pv_l41);
  pv_l43 = pv_add_u64(pv_l42, pv_l38);
  pv_l45 = (UINT64_C(1) < pv_l33);
  if (pv_l45) {
    pv_l44 = pv_l33;
  } else {
    pv_l44 = UINT64_C(1);
  }
  pv_l46 = pv_add_u64(pv_l43, pv_l44);
  pv_l47 = pv_sub_w_u64(pv_l46, UINT64_C(1));
  pv_l48 = pv_sub_w_u64(UINT64_C(0), pv_l44);
  pv_l49 = (pv_l47 & pv_l48);
  pv_l50 = pv_add_u64(UINT64_C(0), pv_l44);
  pv_l51 = pv_sub_w_u64(pv_l50, UINT64_C(1));
  pv_l52 = pv_sub_w_u64(UINT64_C(0), pv_l44);
  pv_l53 = (pv_l51 & pv_l52);
  pv_l54 = pv_add_u64(pv_l53, pv_l49);
  pv_l56 = (UINT64_C(1) < pv_l44);
  if (pv_l56) {
    pv_l55 = pv_l44;
  } else {
    pv_l55 = UINT64_C(1);
  }
  pv_l57 = pv_add_u64(pv_l54, pv_l55);
  pv_l58 = pv_sub_w_u64(pv_l57, UINT64_C(1));
  pv_l59 = pv_sub_w_u64(UINT64_C(0), pv_l55);
  pv_l60 = (pv_l58 & pv_l59);
  pv_l61 = pv_slot(pv_l60, pv_l55);
  pv_l63 = pv_add_u64(UINT64_C(0), pv_l10);
  pv_l64 = pv_sub_w_u64(pv_l63, UINT64_C(1));
  pv_l65 = pv_sub_w_u64(UINT64_C(0), pv_l10);
  pv_l66 = (pv_l64 & pv_l65);
  pv_l67 = pv_add_u64(pv_l66, pv_l9);
  pv_l69 = (UINT64_C(1) < pv_l10);
  if (pv_l69) {
    pv_l68 = pv_l10;
  } else {
    pv_l68 = UINT64_C(1);
  }
  pv_l70 = pv_add_u64(pv_l67, pv_l55);
  pv_l71 = pv_sub_w_u64(pv_l70, UINT64_C(1));
  pv_l72 = pv_sub_w_u64(UINT64_C(0), pv_l55);
  pv_l73 = (pv_l71 & pv_l72);
  pv_l74 = pv_add_u64(pv_l73, pv_l60);
  pv_l76 = (pv_l68 < pv_l55);
  if (pv_l76) {
    pv_l75 = pv_l55;
  } else {
    pv_l75 = pv_l68;
  }
  pv_l77 = pv_add_u64(pv_l74, pv_l75);
  pv_l78 = pv_sub_w_u64(pv_l77, UINT64_C(1));
  pv_l79 = pv_sub_w_u64(UINT64_C(0), pv_l75);
  pv_l80 = (pv_l78 & pv_l79);
  pv_l81 = pv_slot(pv_l80, pv_l75);
  pv_l23 = ((pv_t30)(pv_l4));
  pv_l24 = (*(pv_l23));
  if ((pv_l9) != 0) memcpy(pv_l22, pv_l24, (size_t)(pv_l9));
  pv_l27 = ((pv_l14) == 0 ? (void *)(pv_l22) : (void *)((unsigned char *)(pv_l22) + (pv_l14)));
  if ((pv_l9) != 0) memcpy(pv_l26, pv_l27, (size_t)(pv_l9));
  pv_f13(pv_l0, pv_l61);
  pv_l82 = ((pv_l66) == 0 ? (void *)(pv_l81) : (void *)((unsigned char *)(pv_l81) + (pv_l66)));
  if ((pv_l9) != 0) memcpy(pv_l82, pv_l26, (size_t)(pv_l9));
  pv_l83 = ((pv_l73) == 0 ? (void *)(pv_l81) : (void *)((unsigned char *)(pv_l81) + (pv_l73)));
  if ((pv_l60) != 0) memcpy(pv_l83, pv_l61, (size_t)(pv_l60));
  if ((pv_l80) != 0) memcpy(pv_l6, pv_l81, (size_t)(pv_l80));
  pv_slot_top = pv_l7;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f9(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t1 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t1 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t9 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t1 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t19 pv_l39;
  (void)sizeof(pv_l39);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_l6 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l7 = pv_sub_w_u64(pv_l6, UINT64_C(1));
  pv_l8 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l9 = (pv_l7 & pv_l8);
  pv_l10 = pv_add_u64(pv_l9, UINT64_C(0));
  pv_l12 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l12) {
    pv_l11 = UINT64_C(1);
  } else {
    pv_l11 = UINT64_C(1);
  }
  pv_l13 = pv_add_u64(pv_l10, pv_l11);
  pv_l14 = pv_sub_w_u64(pv_l13, UINT64_C(1));
  pv_l15 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l16 = (pv_l14 & pv_l15);
  pv_l17 = pv_add_u64(UINT64_C(0), pv_l11);
  pv_l18 = pv_sub_w_u64(pv_l17, UINT64_C(1));
  pv_l19 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l20 = (pv_l18 & pv_l19);
  pv_l21 = pv_add_u64(pv_l20, pv_l16);
  pv_l23 = (UINT64_C(1) < pv_l11);
  if (pv_l23) {
    pv_l22 = pv_l11;
  } else {
    pv_l22 = UINT64_C(1);
  }
  pv_l24 = pv_add_u64(pv_l21, pv_l22);
  pv_l25 = pv_sub_w_u64(pv_l24, UINT64_C(1));
  pv_l26 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l27 = (pv_l25 & pv_l26);
  pv_l28 = pv_add_u64(UINT64_C(0), pv_l22);
  pv_l29 = pv_sub_w_u64(pv_l28, UINT64_C(1));
  pv_l30 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l31 = (pv_l29 & pv_l30);
  pv_l32 = pv_add_u64(pv_l31, pv_l27);
  pv_l34 = (UINT64_C(1) < pv_l22);
  if (pv_l34) {
    pv_l33 = pv_l22;
  } else {
    pv_l33 = UINT64_C(1);
  }
  pv_l35 = pv_add_u64(pv_l32, pv_l33);
  pv_l36 = pv_sub_w_u64(pv_l35, UINT64_C(1));
  pv_l37 = pv_sub_w_u64(UINT64_C(0), pv_l33);
  pv_l38 = (pv_l36 & pv_l37);
  pv_l39 = pv_slot(pv_l38, pv_l33);
  pv_f14(pv_l0, pv_l1, pv_l39);
  pv_f15(pv_l0, pv_l39);
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t9 pv_f10(pv_t19 pv_l0) {
  (void)sizeof(pv_l0);
  pv_t9 pv_l1;
  (void)sizeof(pv_l1);
  pv_t21 pv_l2;
  (void)sizeof(pv_l2);
  pv_t9 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_l1 = pv_slot_mark();
  pv_l2 = ((pv_t21)(pv_l0));
  pv_l3 = (*(pv_l2)).f0;
  pv_l4 = (*(pv_l2)).f1;
  pv_l5 = pv_l3;
  pv_l6 = pv_l5;
  pv_slot_top = pv_l1;
  return pv_l6;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f11(void) {
  pv_f16();
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f12(pv_t31 pv_l1) {
  (void)sizeof(pv_l1);
  pv_f17(pv_l1);
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f13(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t19 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t1 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t9 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t1 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t1 pv_l39;
  (void)sizeof(pv_l39);
  pv_t9 pv_l40;
  (void)sizeof(pv_l40);
  pv_t9 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t19 pv_l44;
  (void)sizeof(pv_l44);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_l6 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l7 = pv_sub_w_u64(pv_l6, UINT64_C(1));
  pv_l8 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l9 = (pv_l7 & pv_l8);
  pv_l10 = pv_slot(pv_l9, UINT64_C(1));
  pv_l11 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l12 = pv_sub_w_u64(pv_l11, UINT64_C(1));
  pv_l13 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l14 = (pv_l12 & pv_l13);
  pv_l15 = pv_add_u64(pv_l14, UINT64_C(0));
  pv_l17 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l17) {
    pv_l16 = UINT64_C(1);
  } else {
    pv_l16 = UINT64_C(1);
  }
  pv_l18 = pv_add_u64(pv_l15, pv_l16);
  pv_l19 = pv_sub_w_u64(pv_l18, UINT64_C(1));
  pv_l20 = pv_sub_w_u64(UINT64_C(0), pv_l16);
  pv_l21 = (pv_l19 & pv_l20);
  pv_l22 = pv_add_u64(UINT64_C(0), pv_l16);
  pv_l23 = pv_sub_w_u64(pv_l22, UINT64_C(1));
  pv_l24 = pv_sub_w_u64(UINT64_C(0), pv_l16);
  pv_l25 = (pv_l23 & pv_l24);
  pv_l26 = pv_add_u64(pv_l25, pv_l21);
  pv_l28 = (UINT64_C(1) < pv_l16);
  if (pv_l28) {
    pv_l27 = pv_l16;
  } else {
    pv_l27 = UINT64_C(1);
  }
  pv_l29 = pv_add_u64(pv_l26, pv_l27);
  pv_l30 = pv_sub_w_u64(pv_l29, UINT64_C(1));
  pv_l31 = pv_sub_w_u64(UINT64_C(0), pv_l27);
  pv_l32 = (pv_l30 & pv_l31);
  pv_l33 = pv_add_u64(UINT64_C(0), pv_l27);
  pv_l34 = pv_sub_w_u64(pv_l33, UINT64_C(1));
  pv_l35 = pv_sub_w_u64(UINT64_C(0), pv_l27);
  pv_l36 = (pv_l34 & pv_l35);
  pv_l37 = pv_add_u64(pv_l36, pv_l32);
  pv_l39 = (UINT64_C(1) < pv_l27);
  if (pv_l39) {
    pv_l38 = pv_l27;
  } else {
    pv_l38 = UINT64_C(1);
  }
  pv_l40 = pv_add_u64(pv_l37, pv_l38);
  pv_l41 = pv_sub_w_u64(pv_l40, UINT64_C(1));
  pv_l42 = pv_sub_w_u64(UINT64_C(0), pv_l38);
  pv_l43 = (pv_l41 & pv_l42);
  pv_l44 = pv_slot(pv_l43, pv_l38);
  pv_f18(pv_l0, pv_l10, pv_l44);
  if ((pv_l43) != 0) memcpy(pv_l1, pv_l44, (size_t)(pv_l43));
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f14(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  (void)sizeof(pv_l2);
  pv_t9 pv_l3;
  (void)sizeof(pv_l3);
  pv_t21 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t19 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t1 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t9 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t9 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t1 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t9 pv_l40;
  (void)sizeof(pv_l40);
  pv_t1 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t9 pv_l44;
  (void)sizeof(pv_l44);
  pv_t9 pv_l45;
  (void)sizeof(pv_l45);
  pv_t19 pv_l46;
  (void)sizeof(pv_l46);
  pv_t19 pv_l48;
  (void)sizeof(pv_l48);
  pv_l3 = pv_slot_mark();
  pv_l4 = ((pv_t21)(pv_l0));
  pv_l5 = (*(pv_l4)).f0;
  pv_l6 = (*(pv_l4)).f1;
  pv_l7 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l8 = pv_sub_w_u64(pv_l7, UINT64_C(1));
  pv_l9 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l10 = (pv_l8 & pv_l9);
  pv_l11 = pv_slot(pv_l10, UINT64_C(1));
  pv_l13 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l14 = pv_sub_w_u64(pv_l13, UINT64_C(1));
  pv_l15 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l16 = (pv_l14 & pv_l15);
  pv_l17 = pv_add_u64(pv_l16, UINT64_C(0));
  pv_l19 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l19) {
    pv_l18 = UINT64_C(1);
  } else {
    pv_l18 = UINT64_C(1);
  }
  pv_l20 = pv_add_u64(pv_l17, pv_l18);
  pv_l21 = pv_sub_w_u64(pv_l20, UINT64_C(1));
  pv_l22 = pv_sub_w_u64(UINT64_C(0), pv_l18);
  pv_l23 = (pv_l21 & pv_l22);
  pv_l24 = pv_add_u64(UINT64_C(0), pv_l18);
  pv_l25 = pv_sub_w_u64(pv_l24, UINT64_C(1));
  pv_l26 = pv_sub_w_u64(UINT64_C(0), pv_l18);
  pv_l27 = (pv_l25 & pv_l26);
  pv_l28 = pv_add_u64(pv_l27, pv_l23);
  pv_l30 = (UINT64_C(1) < pv_l18);
  if (pv_l30) {
    pv_l29 = pv_l18;
  } else {
    pv_l29 = UINT64_C(1);
  }
  pv_l31 = pv_add_u64(pv_l28, pv_l29);
  pv_l32 = pv_sub_w_u64(pv_l31, UINT64_C(1));
  pv_l33 = pv_sub_w_u64(UINT64_C(0), pv_l29);
  pv_l34 = (pv_l32 & pv_l33);
  pv_l35 = pv_add_u64(UINT64_C(0), pv_l29);
  pv_l36 = pv_sub_w_u64(pv_l35, UINT64_C(1));
  pv_l37 = pv_sub_w_u64(UINT64_C(0), pv_l29);
  pv_l38 = (pv_l36 & pv_l37);
  pv_l39 = pv_add_u64(pv_l38, pv_l34);
  pv_l41 = (UINT64_C(1) < pv_l29);
  if (pv_l41) {
    pv_l40 = pv_l29;
  } else {
    pv_l40 = UINT64_C(1);
  }
  pv_l42 = pv_add_u64(pv_l39, pv_l40);
  pv_l43 = pv_sub_w_u64(pv_l42, UINT64_C(1));
  pv_l44 = pv_sub_w_u64(UINT64_C(0), pv_l40);
  pv_l45 = (pv_l43 & pv_l44);
  pv_l46 = pv_slot(pv_l45, pv_l40);
  pv_l48 = pv_slot(pv_l45, pv_l40);
  pv_f19(pv_l0, pv_l1, pv_l11);
  pv_f20(pv_l0, pv_l46);
  if ((pv_l45) != 0) memcpy(pv_l48, pv_l46, (size_t)(pv_l45));
  if ((pv_l45) != 0) memcpy(pv_l2, pv_l48, (size_t)(pv_l45));
  pv_slot_top = pv_l3;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f15(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_f21(pv_l0, pv_l1);
  pv_f22(pv_l0, pv_l1);
  pv_f23();
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f16(void) {
  pv_f24();
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f17(pv_t31 pv_l0) {
  (void)sizeof(pv_l0);
  pv_t19 pv_l1;
  (void)sizeof(pv_l1);
  pv_l1 = pv_l0.f0;
  pv_f16();
  free(pv_l1);
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f18(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  (void)sizeof(pv_l2);
  pv_t9 pv_l3;
  (void)sizeof(pv_l3);
  pv_t21 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t1 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t9 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t1 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t19 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t1 pv_l40;
  (void)sizeof(pv_l40);
  pv_t9 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t9 pv_l44;
  (void)sizeof(pv_l44);
  pv_t19 pv_l45;
  (void)sizeof(pv_l45);
  pv_t19 pv_l46;
  (void)sizeof(pv_l46);
  pv_t19 pv_l47;
  (void)sizeof(pv_l47);
  pv_l3 = pv_slot_mark();
  pv_l4 = ((pv_t21)(pv_l0));
  pv_l5 = (*(pv_l4)).f0;
  pv_l6 = (*(pv_l4)).f1;
  pv_l7 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l8 = pv_sub_w_u64(pv_l7, UINT64_C(1));
  pv_l9 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l10 = (pv_l8 & pv_l9);
  pv_l11 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l12 = pv_sub_w_u64(pv_l11, UINT64_C(1));
  pv_l13 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l14 = (pv_l12 & pv_l13);
  pv_l15 = pv_add_u64(pv_l14, UINT64_C(0));
  pv_l17 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l17) {
    pv_l16 = UINT64_C(1);
  } else {
    pv_l16 = UINT64_C(1);
  }
  pv_l18 = pv_add_u64(pv_l15, pv_l16);
  pv_l19 = pv_sub_w_u64(pv_l18, UINT64_C(1));
  pv_l20 = pv_sub_w_u64(UINT64_C(0), pv_l16);
  pv_l21 = (pv_l19 & pv_l20);
  pv_l22 = pv_add_u64(UINT64_C(0), pv_l16);
  pv_l23 = pv_sub_w_u64(pv_l22, UINT64_C(1));
  pv_l24 = pv_sub_w_u64(UINT64_C(0), pv_l16);
  pv_l25 = (pv_l23 & pv_l24);
  pv_l26 = pv_add_u64(pv_l25, pv_l21);
  pv_l28 = (UINT64_C(1) < pv_l16);
  if (pv_l28) {
    pv_l27 = pv_l16;
  } else {
    pv_l27 = UINT64_C(1);
  }
  pv_l29 = pv_add_u64(pv_l26, pv_l27);
  pv_l30 = pv_sub_w_u64(pv_l29, UINT64_C(1));
  pv_l31 = pv_sub_w_u64(UINT64_C(0), pv_l27);
  pv_l32 = (pv_l30 & pv_l31);
  pv_l33 = pv_slot(pv_l32, pv_l27);
  pv_l34 = pv_add_u64(UINT64_C(0), pv_l27);
  pv_l35 = pv_sub_w_u64(pv_l34, UINT64_C(1));
  pv_l36 = pv_sub_w_u64(UINT64_C(0), pv_l27);
  pv_l37 = (pv_l35 & pv_l36);
  pv_l38 = pv_add_u64(pv_l37, pv_l32);
  pv_l40 = (UINT64_C(1) < pv_l27);
  if (pv_l40) {
    pv_l39 = pv_l27;
  } else {
    pv_l39 = UINT64_C(1);
  }
  pv_l41 = pv_add_u64(pv_l38, pv_l39);
  pv_l42 = pv_sub_w_u64(pv_l41, UINT64_C(1));
  pv_l43 = pv_sub_w_u64(UINT64_C(0), pv_l39);
  pv_l44 = (pv_l42 & pv_l43);
  pv_l45 = pv_slot(pv_l44, pv_l39);
  pv_l47 = pv_slot(pv_l44, pv_l39);
  pv_l46 = ((pv_l37) == 0 ? (void *)(pv_l45) : (void *)((unsigned char *)(pv_l45) + (pv_l37)));
  if ((pv_l32) != 0) memcpy(pv_l46, pv_l33, (size_t)(pv_l32));
  if ((pv_l44) != 0) memcpy(pv_l47, pv_l45, (size_t)(pv_l44));
  if ((pv_l44) != 0) memcpy(pv_l2, pv_l47, (size_t)(pv_l44));
  pv_slot_top = pv_l3;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f19(pv_t19 pv_l0, pv_t19 pv_l1, pv_t19 pv_l2) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  (void)sizeof(pv_l2);
  pv_t9 pv_l3;
  (void)sizeof(pv_l3);
  pv_t21 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t9 pv_l12;
  (void)sizeof(pv_l12);
  pv_t1 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t9 pv_l23;
  (void)sizeof(pv_l23);
  pv_t1 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t9 pv_l28;
  (void)sizeof(pv_l28);
  pv_t19 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t9 pv_l35;
  (void)sizeof(pv_l35);
  pv_t1 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t9 pv_l40;
  (void)sizeof(pv_l40);
  pv_t19 pv_l41;
  (void)sizeof(pv_l41);
  pv_t9 pv_l42;
  (void)sizeof(pv_l42);
  pv_t9 pv_l43;
  (void)sizeof(pv_l43);
  pv_t9 pv_l44;
  (void)sizeof(pv_l44);
  pv_t9 pv_l45;
  (void)sizeof(pv_l45);
  pv_t19 pv_l46;
  (void)sizeof(pv_l46);
  pv_t19 pv_l47;
  (void)sizeof(pv_l47);
  pv_l3 = pv_slot_mark();
  pv_l4 = ((pv_t21)(pv_l0));
  pv_l5 = (*(pv_l4)).f0;
  pv_l6 = (*(pv_l4)).f1;
  pv_l7 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l8 = pv_sub_w_u64(pv_l7, UINT64_C(1));
  pv_l9 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l10 = (pv_l8 & pv_l9);
  pv_l11 = pv_add_u64(pv_l10, UINT64_C(0));
  pv_l13 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l13) {
    pv_l12 = UINT64_C(1);
  } else {
    pv_l12 = UINT64_C(1);
  }
  pv_l14 = pv_add_u64(pv_l11, pv_l12);
  pv_l15 = pv_sub_w_u64(pv_l14, UINT64_C(1));
  pv_l16 = pv_sub_w_u64(UINT64_C(0), pv_l12);
  pv_l17 = (pv_l15 & pv_l16);
  pv_l18 = pv_add_u64(UINT64_C(0), pv_l12);
  pv_l19 = pv_sub_w_u64(pv_l18, UINT64_C(1));
  pv_l20 = pv_sub_w_u64(UINT64_C(0), pv_l12);
  pv_l21 = (pv_l19 & pv_l20);
  pv_l22 = pv_add_u64(pv_l21, pv_l17);
  pv_l24 = (UINT64_C(1) < pv_l12);
  if (pv_l24) {
    pv_l23 = pv_l12;
  } else {
    pv_l23 = UINT64_C(1);
  }
  pv_l25 = pv_add_u64(pv_l22, pv_l23);
  pv_l26 = pv_sub_w_u64(pv_l25, UINT64_C(1));
  pv_l27 = pv_sub_w_u64(UINT64_C(0), pv_l23);
  pv_l28 = (pv_l26 & pv_l27);
  pv_l29 = pv_slot(pv_l28, pv_l23);
  pv_l30 = pv_add_u64(UINT64_C(0), pv_l23);
  pv_l31 = pv_sub_w_u64(pv_l30, UINT64_C(1));
  pv_l32 = pv_sub_w_u64(UINT64_C(0), pv_l23);
  pv_l33 = (pv_l31 & pv_l32);
  pv_l34 = pv_add_u64(pv_l33, pv_l28);
  pv_l36 = (UINT64_C(1) < pv_l23);
  if (pv_l36) {
    pv_l35 = pv_l23;
  } else {
    pv_l35 = UINT64_C(1);
  }
  pv_l37 = pv_add_u64(pv_l34, pv_l35);
  pv_l38 = pv_sub_w_u64(pv_l37, UINT64_C(1));
  pv_l39 = pv_sub_w_u64(UINT64_C(0), pv_l35);
  pv_l40 = (pv_l38 & pv_l39);
  pv_l42 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l43 = pv_sub_w_u64(pv_l42, UINT64_C(1));
  pv_l44 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l45 = (pv_l43 & pv_l44);
  pv_l46 = pv_slot(pv_l45, UINT64_C(1));
  pv_l47 = pv_slot(pv_l45, UINT64_C(1));
  pv_l41 = ((pv_l33) == 0 ? (void *)(pv_l1) : (void *)((unsigned char *)(pv_l1) + (pv_l33)));
  if ((pv_l28) != 0) memcpy(pv_l29, pv_l41, (size_t)(pv_l28));
  if ((pv_l45) != 0) memcpy(pv_l47, pv_l46, (size_t)(pv_l45));
  if ((pv_l45) != 0) memcpy(pv_l2, pv_l47, (size_t)(pv_l45));
  pv_slot_top = pv_l3;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f20(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t1 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t1 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t19 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t1 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t19 pv_l40;
  (void)sizeof(pv_l40);
  pv_t19 pv_l41;
  (void)sizeof(pv_l41);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_l6 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l7 = pv_sub_w_u64(pv_l6, UINT64_C(1));
  pv_l8 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l9 = (pv_l7 & pv_l8);
  pv_l10 = pv_add_u64(pv_l9, UINT64_C(0));
  pv_l12 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l12) {
    pv_l11 = UINT64_C(1);
  } else {
    pv_l11 = UINT64_C(1);
  }
  pv_l13 = pv_add_u64(pv_l10, pv_l11);
  pv_l14 = pv_sub_w_u64(pv_l13, UINT64_C(1));
  pv_l15 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l16 = (pv_l14 & pv_l15);
  pv_l17 = pv_add_u64(UINT64_C(0), pv_l11);
  pv_l18 = pv_sub_w_u64(pv_l17, UINT64_C(1));
  pv_l19 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l20 = (pv_l18 & pv_l19);
  pv_l21 = pv_add_u64(pv_l20, pv_l16);
  pv_l23 = (UINT64_C(1) < pv_l11);
  if (pv_l23) {
    pv_l22 = pv_l11;
  } else {
    pv_l22 = UINT64_C(1);
  }
  pv_l24 = pv_add_u64(pv_l21, pv_l22);
  pv_l25 = pv_sub_w_u64(pv_l24, UINT64_C(1));
  pv_l26 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l27 = (pv_l25 & pv_l26);
  pv_l28 = pv_slot(pv_l27, pv_l22);
  pv_l29 = pv_add_u64(UINT64_C(0), pv_l22);
  pv_l30 = pv_sub_w_u64(pv_l29, UINT64_C(1));
  pv_l31 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l32 = (pv_l30 & pv_l31);
  pv_l33 = pv_add_u64(pv_l32, pv_l27);
  pv_l35 = (UINT64_C(1) < pv_l22);
  if (pv_l35) {
    pv_l34 = pv_l22;
  } else {
    pv_l34 = UINT64_C(1);
  }
  pv_l36 = pv_add_u64(pv_l33, pv_l34);
  pv_l37 = pv_sub_w_u64(pv_l36, UINT64_C(1));
  pv_l38 = pv_sub_w_u64(UINT64_C(0), pv_l34);
  pv_l39 = (pv_l37 & pv_l38);
  pv_l40 = pv_slot(pv_l39, pv_l34);
  pv_l41 = ((pv_l32) == 0 ? (void *)(pv_l40) : (void *)((unsigned char *)(pv_l40) + (pv_l32)));
  if ((pv_l27) != 0) memcpy(pv_l41, pv_l28, (size_t)(pv_l27));
  if ((pv_l39) != 0) memcpy(pv_l1, pv_l40, (size_t)(pv_l39));
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f21(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f22(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_f25(pv_l0, pv_l1);
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f23(void) {
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f24(void) {
  return;
  pv_abort("core function reached its end");
}
static inline pv_t2 pv_f25(pv_t19 pv_l0, pv_t19 pv_l1) {
  (void)sizeof(pv_l0);
  (void)sizeof(pv_l1);
  pv_t9 pv_l2;
  (void)sizeof(pv_l2);
  pv_t21 pv_l3;
  (void)sizeof(pv_l3);
  pv_t9 pv_l4;
  (void)sizeof(pv_l4);
  pv_t9 pv_l5;
  (void)sizeof(pv_l5);
  pv_t9 pv_l6;
  (void)sizeof(pv_l6);
  pv_t9 pv_l7;
  (void)sizeof(pv_l7);
  pv_t9 pv_l8;
  (void)sizeof(pv_l8);
  pv_t9 pv_l9;
  (void)sizeof(pv_l9);
  pv_t9 pv_l10;
  (void)sizeof(pv_l10);
  pv_t9 pv_l11;
  (void)sizeof(pv_l11);
  pv_t1 pv_l12;
  (void)sizeof(pv_l12);
  pv_t9 pv_l13;
  (void)sizeof(pv_l13);
  pv_t9 pv_l14;
  (void)sizeof(pv_l14);
  pv_t9 pv_l15;
  (void)sizeof(pv_l15);
  pv_t9 pv_l16;
  (void)sizeof(pv_l16);
  pv_t9 pv_l17;
  (void)sizeof(pv_l17);
  pv_t9 pv_l18;
  (void)sizeof(pv_l18);
  pv_t9 pv_l19;
  (void)sizeof(pv_l19);
  pv_t9 pv_l20;
  (void)sizeof(pv_l20);
  pv_t9 pv_l21;
  (void)sizeof(pv_l21);
  pv_t9 pv_l22;
  (void)sizeof(pv_l22);
  pv_t1 pv_l23;
  (void)sizeof(pv_l23);
  pv_t9 pv_l24;
  (void)sizeof(pv_l24);
  pv_t9 pv_l25;
  (void)sizeof(pv_l25);
  pv_t9 pv_l26;
  (void)sizeof(pv_l26);
  pv_t9 pv_l27;
  (void)sizeof(pv_l27);
  pv_t19 pv_l28;
  (void)sizeof(pv_l28);
  pv_t9 pv_l29;
  (void)sizeof(pv_l29);
  pv_t9 pv_l30;
  (void)sizeof(pv_l30);
  pv_t9 pv_l31;
  (void)sizeof(pv_l31);
  pv_t9 pv_l32;
  (void)sizeof(pv_l32);
  pv_t9 pv_l33;
  (void)sizeof(pv_l33);
  pv_t9 pv_l34;
  (void)sizeof(pv_l34);
  pv_t1 pv_l35;
  (void)sizeof(pv_l35);
  pv_t9 pv_l36;
  (void)sizeof(pv_l36);
  pv_t9 pv_l37;
  (void)sizeof(pv_l37);
  pv_t9 pv_l38;
  (void)sizeof(pv_l38);
  pv_t9 pv_l39;
  (void)sizeof(pv_l39);
  pv_t19 pv_l40;
  (void)sizeof(pv_l40);
  pv_l2 = pv_slot_mark();
  pv_l3 = ((pv_t21)(pv_l0));
  pv_l4 = (*(pv_l3)).f0;
  pv_l5 = (*(pv_l3)).f1;
  pv_l6 = pv_add_u64(UINT64_C(0), UINT64_C(1));
  pv_l7 = pv_sub_w_u64(pv_l6, UINT64_C(1));
  pv_l8 = pv_sub_w_u64(UINT64_C(0), UINT64_C(1));
  pv_l9 = (pv_l7 & pv_l8);
  pv_l10 = pv_add_u64(pv_l9, UINT64_C(0));
  pv_l12 = (UINT64_C(1) < UINT64_C(1));
  if (pv_l12) {
    pv_l11 = UINT64_C(1);
  } else {
    pv_l11 = UINT64_C(1);
  }
  pv_l13 = pv_add_u64(pv_l10, pv_l11);
  pv_l14 = pv_sub_w_u64(pv_l13, UINT64_C(1));
  pv_l15 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l16 = (pv_l14 & pv_l15);
  pv_l17 = pv_add_u64(UINT64_C(0), pv_l11);
  pv_l18 = pv_sub_w_u64(pv_l17, UINT64_C(1));
  pv_l19 = pv_sub_w_u64(UINT64_C(0), pv_l11);
  pv_l20 = (pv_l18 & pv_l19);
  pv_l21 = pv_add_u64(pv_l20, pv_l16);
  pv_l23 = (UINT64_C(1) < pv_l11);
  if (pv_l23) {
    pv_l22 = pv_l11;
  } else {
    pv_l22 = UINT64_C(1);
  }
  pv_l24 = pv_add_u64(pv_l21, pv_l22);
  pv_l25 = pv_sub_w_u64(pv_l24, UINT64_C(1));
  pv_l26 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l27 = (pv_l25 & pv_l26);
  pv_l28 = pv_slot(pv_l27, pv_l22);
  pv_l29 = pv_add_u64(UINT64_C(0), pv_l22);
  pv_l30 = pv_sub_w_u64(pv_l29, UINT64_C(1));
  pv_l31 = pv_sub_w_u64(UINT64_C(0), pv_l22);
  pv_l32 = (pv_l30 & pv_l31);
  pv_l33 = pv_add_u64(pv_l32, pv_l27);
  pv_l35 = (UINT64_C(1) < pv_l22);
  if (pv_l35) {
    pv_l34 = pv_l22;
  } else {
    pv_l34 = UINT64_C(1);
  }
  pv_l36 = pv_add_u64(pv_l33, pv_l34);
  pv_l37 = pv_sub_w_u64(pv_l36, UINT64_C(1));
  pv_l38 = pv_sub_w_u64(UINT64_C(0), pv_l34);
  pv_l39 = (pv_l37 & pv_l38);
  pv_l40 = ((pv_l32) == 0 ? (void *)(pv_l1) : (void *)((unsigned char *)(pv_l1) + (pv_l32)));
  if ((pv_l27) != 0) memcpy(pv_l28, pv_l40, (size_t)(pv_l27));
  pv_slot_top = pv_l2;
  return;
  pv_abort("core function reached its end");
}

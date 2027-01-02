/* Generated from checked Proverb core. Internal C11 representation. */
#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#if defined(__GNUC__) || defined(__clang__)
# define PV_UNUSED __attribute__((unused))
#else
# define PV_UNUSED
#endif
#if !defined(_WIN32) && (defined(__GNUC__) || defined(__clang__))
# define PV_PRIVATE __attribute__((visibility("hidden")))
#else
# define PV_PRIVATE
#endif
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
/* The arithmetic library includes all operations of each width.
   Clang diagnoses even unused inline helpers in the main file. */
#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#endif
_Noreturn static inline void pv_abort(const char *reason) {
  fputs("proverb: ", stderr); fputs(reason, stderr); fputc('\n', stderr);
  abort();
}
/* Manipulate the pointer object's representation in native byte order.
   This also works on null and on tags outside the allocation. No C
   pointer arithmetic crosses an object boundary. */
static inline void *pv_pointer_tag(void *p, uintptr_t add, uintptr_t clear) {
  _Static_assert(sizeof p == sizeof add, "pointer tag word");
  unsigned char *bytes = (unsigned char *)&p;
  const unsigned char *set = (const unsigned char *)&add;
  const unsigned char *unset = (const unsigned char *)&clear;
  for (size_t i = 0; i < sizeof p; ++i) {
    bytes[i] = (unsigned char)((bytes[i] | set[i]) & ~unset[i]);
  }
  return p;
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
#ifdef __clang__
#pragma clang diagnostic pop
#endif
#include <limits.h>
_Static_assert(CHAR_BIT == 8, "Proverb requires 8-bit bytes");
_Static_assert(sizeof(void *) * CHAR_BIT == 64, "Proverb target pointer width mismatch");
#if !defined(__BYTE_ORDER__) || !defined(__ORDER_LITTLE_ENDIAN__)
#error Proverb requires target byte order information
#elif __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error Proverb target byte order mismatch
#endif
typedef struct pv_s0_Content_u32 pv_s0_Content_u32;
typedef struct pv_s1_Beside pv_s1_Beside;
typedef struct pv_s2_Guard pv_s2_Guard;
typedef struct pv_s3_Content_Static_u32 pv_s3_Content_Static_u32;
typedef uint32_t * pv_t12_pointer;
typedef pv_t12_pointer * pv_t15_pointer;
struct pv_s0_Content_u32 {
  uint32_t content;
};
struct pv_s1_Beside {
  uint32_t tag;
  pv_s0_Content_u32 c;
};
struct pv_s2_Guard {
  uint32_t n;
};
struct pv_s3_Content_Static_u32 {
  pv_t12_pointer content;
};
_Static_assert(sizeof(uint32_t) == 4 && _Alignof(uint32_t) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(bool) == 1 && _Alignof(bool) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(uint32_t) == 4 && _Alignof(uint32_t) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(uint8_t) == 1 && _Alignof(uint8_t) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(int8_t) == 1 && _Alignof(int8_t) == 1, "Proverb layout rule mismatch");
_Static_assert(sizeof(uint16_t) == 2 && _Alignof(uint16_t) == 2, "Proverb layout rule mismatch");
_Static_assert(sizeof(int16_t) == 2 && _Alignof(int16_t) == 2, "Proverb layout rule mismatch");
_Static_assert(sizeof(int32_t) == 4 && _Alignof(int32_t) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(uint64_t) == 8 && _Alignof(uint64_t) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(int64_t) == 8 && _Alignof(int64_t) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_s0_Content_u32) == 4 && _Alignof(pv_s0_Content_u32) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t12_pointer) == 8 && _Alignof(pv_t12_pointer) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_s1_Beside) == 8 && _Alignof(pv_s1_Beside) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_s2_Guard) == 4 && _Alignof(pv_s2_Guard) == 4, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_t15_pointer) == 8 && _Alignof(pv_t15_pointer) == 8, "Proverb layout rule mismatch");
_Static_assert(sizeof(pv_s3_Content_Static_u32) == 8 && _Alignof(pv_s3_Content_Static_u32) == 8, "Proverb layout rule mismatch");
static inline void pv_fn0_put_first(pv_s0_Content_u32 *, pv_s0_Content_u32 *);
static inline void pv_fn1_put_u32(pv_s0_Content_u32 *, uint32_t);
static inline void pv_fn2_put_in(pv_s1_Beside *, uint32_t);
static inline uint32_t pv_fn3_exchange_u32(pv_s0_Content_u32 *, uint32_t);
static inline uint32_t pv_fn4_u8_val(uint8_t *);
static inline uint32_t pv_fn5_u64_val(uint64_t *);
static inline uint32_t pv_fn6_u32_mix8(uint32_t *, uint8_t);
static inline uint32_t pv_fn7_u32_mix16(uint32_t *, uint16_t);
static inline uint32_t pv_fn8_u8_big(uint8_t *);
static inline void pv_fn9_guard_drop(pv_s2_Guard *);
static inline uint32_t pv_fn12_main(void);
static pv_s3_Content_Static_u32 pv_data0_LOG;
static const uint32_t pv_data1_N;
static pv_s3_Content_Static_u32 pv_data0_LOG = { .content = ((pv_t12_pointer)&pv_data1_N) };
static const uint32_t pv_data1_N = UINT32_C(7);
static inline void pv_store_bytes(void *dst, const void *src, size_t n) {
  unsigned char *d = dst; const unsigned char *s = src;
  for (size_t i = 0; i < n; ++i) d[i] = s[i];
}
#if defined(__GNUC__) || defined(__clang__)
#define pv_store_scalar(T, dst, src) do { typedef T pv_alias_t __attribute__((__may_alias__)); *(pv_alias_t *)(dst) = (src); } while (0)
#else
#define pv_store_scalar(T, dst, src) pv_store_bytes((dst), &(src), sizeof(src))
#endif
static inline uint32_t pv_read0(const void *p) { uint32_t x; memcpy(&x, p, sizeof x); return x; }
static inline pv_t12_pointer pv_read12(const void *p) { pv_t12_pointer x; memcpy(&x, p, sizeof x); return x; }
static inline void pv_fn0_put_first(pv_s0_Content_u32 * t_0 PV_UNUSED, pv_s0_Content_u32 * t_1 PV_UNUSED) {
  pv_fn1_put_u32(&((*t_0)), UINT32_C(9));
  return;
}
static inline void pv_fn1_put_u32(pv_s0_Content_u32 * c PV_UNUSED, uint32_t v PV_UNUSED) {
  pv_t12_pointer p PV_UNUSED;
  p = &(c->content);
  { uint32_t pv_value = v; pv_store_scalar(uint32_t, &((*(p))), pv_value); }
  return;
}
static inline void pv_fn2_put_in(pv_s1_Beside * b PV_UNUSED, uint32_t v PV_UNUSED) {
  pv_t12_pointer p PV_UNUSED;
  p = &(b->c.content);
  { uint32_t pv_value = v; pv_store_scalar(uint32_t, &((*(p))), pv_value); }
  return;
}
static inline uint32_t pv_fn3_exchange_u32(pv_s0_Content_u32 * c PV_UNUSED, uint32_t v PV_UNUSED) {
  pv_t12_pointer t2 PV_UNUSED;
  uint32_t old PV_UNUSED;
  t2 = &(c->content);
  old = pv_read0(&((*(t2))));
  { uint32_t pv_value = v; pv_store_scalar(uint32_t, &((*(t2))), pv_value); }
  return old;
}
static inline uint32_t pv_fn4_u8_val(uint8_t * x PV_UNUSED) {
  return UINT32_C(10);
}
static inline uint32_t pv_fn5_u64_val(uint64_t * x PV_UNUSED) {
  return UINT32_C(20);
}
static inline uint32_t pv_fn6_u32_mix8(uint32_t * x PV_UNUSED, uint8_t r PV_UNUSED) {
  return UINT32_C(10);
}
static inline uint32_t pv_fn7_u32_mix16(uint32_t * x PV_UNUSED, uint16_t r PV_UNUSED) {
  return UINT32_C(20);
}
static inline uint32_t pv_fn8_u8_big(uint8_t * x PV_UNUSED) {
  return UINT32_C(100);
}
static inline void pv_fn9_guard_drop(pv_s2_Guard * self PV_UNUSED) {
  return;
}
static inline uint32_t pv_fn12_main(void) {
  pv_t15_pointer t0 PV_UNUSED;
  pv_t12_pointer x PV_UNUSED;
  t0 = ((pv_t12_pointer *)&(pv_data0_LOG.content));
  x = pv_read12(&((*(t0))));
  return UINT32_C(0);
}

int main(void){return (int)pv_fn12_main();}

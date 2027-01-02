# Shifts by their mathematical meaning (RFC 0033)

2026-12-09

- `x << n` means `x * 2^n` and `x >> n` means `floor(x / 2^n)` for every
  amount. `<<` is checked, or proved where facts show it fits, like `+`
  and `*`; `>>` never fails. Wrapping stays explicit (`wrapping_shl`).
- `<<` and `>>` take an amount of any unsigned integer type; the shift
  methods keep `u32`. `checked_shr` and `overflowing_shr` stay.
- The owner accepted the RFC on PR #137 (2026-12-09) for implementation on
  PR #132.

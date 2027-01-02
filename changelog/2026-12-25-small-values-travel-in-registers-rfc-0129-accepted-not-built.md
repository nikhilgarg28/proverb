# Small values travel in registers (RFC 0129, accepted, not built)

2026-12-25

- Ordinary functions will pass and return values of up to four words in registers,
  and arrays of small numbers in vector registers.
  No rule changes: `trust.abi.foreign` leaves their convention to the
  implementation, and `extern fn` keeps the C convention.

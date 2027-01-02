# Explicit lending and iterator loop heads (RFC 0092)

2026-12-20

- Write `using` around shared and exclusive loans. The proposed implicit
  receiver adjustment is withdrawn. Collection loops now require a
  written iterator or conversion. Existing iterator places can still be
  stepped in place (`ops.for.consume`, `ops.for.lend`, `ops.for.place`).

# Tuple comparison arity

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0064, 2026-12-12
- **Blocks:** std tuple comparison implementations (RFC 0064 build)
- **Rules:** `gen.std.tuple-impl`

RFC 0005 T1-T2 has the compiler generate tuple comparison
implementations at each used arity, with no cap. Generated implementations
must live in a place std owns (orphan rule), and generating them per build
needs a scan of every package first.

## Question

Should tuple comparison implementations be generated per arity used, or be a fixed set in std? See design/rfcs/0064-tuple-comparison-arity.md.

## Decisions

| # | Question | Decision |
|---|---|---|
| 1 | Where do tuple comparison implementations live? | Owner, 2026-12-12: in std, for 1 to 12 components, written from a template; no build-time generation (Rust's choice). Raising to 20 is allowed if needed. |


## Log

- 2026-12-12: owner chose a fixed set in std, 1 to 12 components (thread "Close elab gaps in litmus programs"); RFC 0064 drafted.
- 2026-12-12: owner accepted RFC 0064 (decision card in the same thread).

# Which rule requires one pattern per runtime payload field?

- **Kind:** decision
- **Status:** open
- **Blocks:** a rule citation for enum_wrong_arity.reject in the shared reference
- **Rules:** `types.enum`, `ops.pat.forms`

## Question

For `enum E { A(u32, u32) }`, should the reference reject both
`E::A(a)` and `E::A(a, b, c)` under an existing rule when there is no
rest pattern? Which rule?

## Options

1. Read “Rust-like match” in `types.enum` together with `ops.pat.forms`
   as requiring one pattern per payload position unless a rest covers it.
2. Keep a gap until a design change states the count explicitly.

## Log

### 2026-12-30, PR 1091

P0201 specifies the compiler outcome for both directions. The decided
litmus logic-match-refine/enum-matches-evidence-variant-3 covers an extra
position in a logical match. The runtime pattern grammar describes rest
syntax without an explicit count. The review requests a runtime rejection.

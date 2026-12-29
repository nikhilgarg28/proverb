# Resolve an arithmetic argument using a quantified proof parameter

- **Kind:** task
- **Status:** open
- **Blocks:** using an index expression inside a proof without repeating its type
- **Rules:** `logic.prop.forall`, `types.logical`

## Goal

Use the written type of a quantified variable when a proof closure
omits that same type. Resolve arithmetic on that variable in the
ordinary type check. Keep the final check of the proof and its indices.

## Reproducer

```proverb-loose
pub fn client() {
    let h: @(forall |i: Nat| i === i) = |_i| _;
    let _ok: @(forall |i: Nat| i + 0 === i + 0) = |i| h(i + 0);
}
```

On `6537054ed`, the last addition gives P0300 about a call whose
implementations the compiler could not find. Writing `|i: Nat|` checks.
This requires no generic argument inference.

## Done when

Both forms check. Replacing only the argument by `i + 1` must fail at
the proof. Include a non-`Nat` domain and a closure under a proposition
constructor. Do not select a numeric type by default for an arbitrary
untyped proof variable or recursively search the caller's proof terms.

## Log

### 2026-12-29, PR #973

Reduced from the indexed byte copy on #974. In the constructor,
`sym(hit(i + 0, lo, _))` worked with `|i: Nat, lo|`. Naming the
proposition of `hit` or specifying `sym<Nat>` left the P0300 in place.
The explicit binder also exposed the intended P0312 for `i + 1`.

# Two litmus programs pass a borrowed parameter on without a mode

- **Kind:** decision
- **Status:** closed
- **Closed by:** the pull request that wrote the modes into the two programs
- **Rules:** `values.modes.call-site`, `values.alias`

## Question

`values.modes.call-site` says an argument is marked with the mode of its
parameter, and `values.alias` says a parameter or alias held by `&` is
"passed on as `&x` or `&mut x`". Two litmus programs pass one on bare:

```proverb
// logic-prop/witness-as-logical-result.accept.prvb
fn user(xs: &[u32]) {
    let (found, i) = find(xs, 7);       // find takes xs: &[u32]
```

```proverb
// fn-accessor/accessor-no-yield-fact.reject.prvb (rejected for another reason)
fn bad(v: &mut Vec<u32>) needs(@(v === [10])) {
    let e = slot(v);                    // slot takes v: &mut Vec<u32>
```

Every other program writes the mode, as
`values-alias/alias-returned-final.accept.prvb` does: `first_mut(&mut v)`.
The type checker follows the rules and reports P0202 for both, so the
first, an accepted program, is listed in
`compiler/crates/types/tests/litmus.txt`.

## Options

1. The programs are wrong: write `find(&xs, 7)` and `slot(&mut v)`. The
   second also binds an accessor's result with `let e = ..`, which names a
   place only as `let e = &mut ..`.
2. A local held by a mode may be passed bare to a parameter of the same
   mode, and the rules say so.

## Log

### 2026-11-30, type checking

Found when the type checker was run over the litmus programs.

### 2026-11-30, owner, in conversation on #11

The specification is right; the programs are wrong. Both now write the
mode: `find(&xs, 7)`, and `let e = &mut slot(&mut v);` with `e` read as
the value it names.

# Forms of logical code that the compiler refuses with P0300

- **Kind:** task
- **Status:** open
- **Rules:** `logic.match.rest`, `logic.fn.opaque`

## Goal

Build these forms, which the rules allow and the compiler answers with "not
supported yet":

| Form | Example | Until then |
|---|---|---|
| Alternatives in a `match` of a `logic fn` | `match e { E::A => 0, E::B \| E::C => 1 }` | an arm for each |
| A proof closure in run-time code | `let k: @(forall \|i: Nat\| i < 5 ==> i < 9) = \|i: Nat, p: @(i < 5)\| _;` | `let k = prove!(forall \|i: Nat\| i < 5 ==> i < 9);`, or a lemma |

And one that `_` proves for a logical struct and not for a run-time one:

```proverb
struct P { now: u32, was: u32 }
logic fn same(p: Snap<P>) -> Snap<P> { p }

logic fn at(p: Snap<P>, h: @(same(p) === p)) -> @(p.now === same(p).now) {
    _                                       // P0312
}
```

`g.substitute().check()` proves it once strategies read run-time structs (PR 658).

## Log

### 2026-12-24
Found while converting proofs that used `rewrite` (RFC 0120).

# RFC 0040: What a loop's exits prove

- **Status:** proposed
- **Issue:** issues/loop-exits.md
- **Supersedes:** none

## Summary

Two additions let a program state and use what holds after a loop, in
the forms the language already has for branches and functions:

- `while h: c { .. }` names the condition, as `if h: c` does: `h` proves
  `c` in the body, and `!c` after a loop that no `break` leaves.
- A loop may carry a `gives(..)` block, as a function does, with proofs
  and permissions. Every exit (the false condition, and each `break`)
  must provide each entry, as a hole or by type, or explicitly with
  `break # (p)`. The loop is then an expression with a contract, bound as
  a call is: `let r # (e) = loop gives(@Q) { .. };`.

Today `logic.facts.loop-exit` gives the negated condition only after a
loop with no `break`; with one, a fact must be threaded through a kept
`let mut` binding (`logic.kept`) assigned before every `break`. The owner
asked on 2026-12-09 for a way to know after a loop, breaks included, that
its condition ended, keeping the language self-consistent and every proof
explicitly capturable. Core needs nothing new: a loop's exit is a join
point with parameters (`core.check.loop`), and each proof is one.

Accepting this RFC authorizes the proposed chapter 40 and its 20 package
examples. Nothing has run; every example is `unparsed`, since the parser
reads neither `while h:` nor a loop's `gives` yet.

## Motivation

```
fn find(v: &[u32], k: u32) -> (i: usize) gives(@(i < v.len() ==> v[i] === k)) {
    let mut i = 0;
    while i < v.len() {
        if v[i] == k { break; }
        i = i + 1;
    }
    i            // what is known here? Nothing about either exit.
}
```

With this RFC:

```
    let _ # (e) = while h: i < v.len() gives(@(i < v.len() ==> v[i] === k)) {
        if v[i] == k { break; }       // proves it: v[i] === k is known here
        i = i + 1;                    // h: i < v.len() makes v[i] in bounds
    };                                // the false condition proves it: i < v.len() is false
    i # (e)
```

## Design

- **Named condition** (`ops.loop.named`). `while h: c` follows
  `if h: c`: `@C` in the body. After the loop, `@!C` when no `break`
  leaves it; otherwise `h` is out of scope there, with an error that
  points to `gives`. `while h: let p = e` follows RFC 0039's named `let`.
- **Loop `gives`** (`ops.loop.gives`). Same syntax and meaning as a
  function's `gives`, with the loop's exits in place of its returns. Each
  exit discharges each entry as a hole, or explicitly: `break # (p)`, as
  `return e # (p)`. The condition-false exit knows `!C`, the kept
  bindings, and whatever the code before the test knows. On `while`,
  `while let`, `for` and `loop` alike.
- **Explicit capture.** Every proof an exit produces can be written: the
  condition by its name, each `break`'s by `# (..)`, and the result by
  the `gives` entry's name. The condition-false exit has no place to write
  a proof term, so an explicit proof there is written by making that exit
  a `break`: `loop { if h: !c { break # (p); } .. }`, which means the same
  loop (L6). Nothing is known after a loop that cannot be named.
- **A loop binds like a call** (L7). A loop with a `gives` is an
  expression with a contract: `let r # (e) = loop ..;` binds the value
  and the proofs, `let _ # (e) = while ..;` the proofs, and unbound
  entries enter the scope unnamed, as a call's do
  (`fn.contract.explicit`). The block's own names label entries, for
  `break # {h: p}`, as a function's do (`fn.contract.scope`).
- **What `gives` holds** (L5). What a function's holds
  (`fn.contract.only`): proofs and permissions. Logical values are not
  contract entries for functions either; a function returns them as
  results, and a loop as its `break` value.
- **No invariant construct.** The owner's direction: kept proof bindings
  (`logic.kept`) are the invariants, re-proved where they are assigned,
  and in scope at every exit. Chapter 40 shows the sum, the search, a
  `for` over a range, `while let` over an iterator, nested loops and
  `continue`.
- **Scope and versions.** `gives` entries are templates over the exit's
  versions, as kept bindings are, and name only what is in scope before
  the loop. The condition-false exit knows only `!C`, kept
  bindings and facts about places the loop does not write
  (`core.check.loop`).

### Core and elaboration

The loop's exit join point gets one proof parameter per `gives` entry.
Each `break` passes its proofs as arguments (`break L(t..)`); the
condition-false exit passes holes, filled by the search. The code after
the loop binds the entries. `while h: c` is the named `if` on the
condition at the loop's head, with `h` an exit parameter when no `break`
exists. This is `core.check.loop` as it stands.

## Rules

| Rule | Examples |
|---|---|
| `ops.loop.gives` | `litmus-packages/loop-exits/body-local.reject.json`, `litmus-packages/loop-exits/break-explicit.accept.json`, `litmus-packages/loop-exits/break-proofs-without-gives.reject.json`, `litmus-packages/loop-exits/break-value.accept.json`, `litmus-packages/loop-exits/continue-not-exit.accept.json`, `litmus-packages/loop-exits/for-gives.accept.json`, `litmus-packages/loop-exits/gives-disjunction.accept.json`, `litmus-packages/loop-exits/gives-name-in-body.reject.json`, `litmus-packages/loop-exits/gives-unproved-break.reject.json`, `litmus-packages/loop-exits/inner-break.reject.json`, `litmus-packages/loop-exits/kept-at-exit.accept.json`, `litmus-packages/loop-exits/loop-gives.accept.json`, `litmus-packages/loop-exits/no-exit.accept.json`, `litmus-packages/loop-exits/stale-before-loop.reject.json`, `litmus-packages/loop-exits/unnamed-entry.accept.json`, `litmus-packages/loop-exits/while-let-gives.accept.json`, `litmus-packages/loop-exits/wrong-explicit.reject.json` |
| `ops.loop.named` | `litmus-packages/loop-exits/named-condition-break.reject.json`, `litmus-packages/loop-exits/named-condition.accept.json`, `litmus-packages/loop-exits/while-let-exit.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `logic.facts.loop-exit` | After a loop with a `break`, its `gives` is known too. |
| `syntax.expr` | `while` takes `name :`; loops take `gives(..)`; `break` takes `# (proofs)`. |
| `syntax.lex.contextual` | `gives` before `(` after a loop's complete head. |
| `ops.match.while-let` | A loop's `gives` gives facts after the loop too. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `gives` entries are proof types, checked as a function's are. |
| Contracts, logic and proofs | New facts after loops; each is a proof passed at an exit, discharged as a hole or explicitly. No new axiom. |
| Ownership and permissions | A permission entry is passed at each exit, found by exact type or explicitly, as at a `return`; the code after the loop binds it as a call's (L5, L7). |
| Erasure and runtime behavior | Proofs are erased; no run-time effect. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | New: an exit that cannot prove an entry (at that exit); `h` used after a loop a `break` leaves. |
| Trust model and Lean model | No trust change. Grammar, check and elaboration models gain the forms; Core is unchanged. |

## Alternatives

- **Keep kept bindings only** (L1 (c)): no new syntax, but each exit
  fact must be a `let mut` proof initialized before the loop and assigned
  before each `break`; the condition-false exit cannot be named at all.
- **An automatic disjunction** (L1 (b)): `while h: c` with breaks gives
  `h: @(!C || P1 || ..)`, each `Pi` from `break # (pi)`. No declared
  proposition, but users must eliminate a disjunction they never wrote,
  and a `break` without a proof would make the whole fact useless.
- **A Dafny-style loop `invariant`/`ensures`**: `gives` is the `ensures`
  half, in the function spelling; invariants stay kept bindings.

## Prior art

Dafny and Why3 state loop invariants and know their negated guard after a
loop; a `break` must establish what the loop's caller expects. Lean's
`for`/`while` in `do` notation thread state, not proofs. Rust's
`break value` is the model for `break e # (p)`.

## Unresolved questions

Decisions L1 to L7 are on [loop-exits](../../issues/loop-exits.md), each
with a recommendation, awaiting the owner; they block the build. A
`gives` cannot name the value a `break v` gives the loop (there is no
result name for a loop); a later RFC may add one. Loop labels do not
exist in the language; a labeled `break` would prove the
`gives` of the loop it leaves, when labels come.

Implementation sequence, in one build PR after acceptance: (1) parser
and Lean grammar model (`lean-compare parse`); (2) type checking of
`gives` and the named condition, Lean check reference; (3) elaboration:
exit parameters, holes at the condition-false exit, `break # (..)`
arguments; (4) the examples as source-run tests.

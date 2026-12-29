# RFC 0171: Only a test proves a CPU feature

- **Status:** accepted
- **Issue:** issues/asm-cpu-features.md
- **Supersedes:** none

## Summary

`has_popcnt()` is the one way to learn that the CPU has `popcnt`. Where the program is built only for CPUs that
have it, the call is the constant `true`, and an optimized build keeps nothing of it. RFC 0121 had a second way: in such a build, proofs
knew the feature without a call. That goes.

## Motivation

An instruction that not every CPU has asks for a proof, such as `@Has(Popcnt)`. RFC 0121 made that a known fact
wherever `cfg(target_feature = "popcnt")` holds. The build showed what this needs:

- the core would have to know the features of the build's target, and gain an axiom that says `Has(f)` for each
  of them. No proposition of a library is an axiom of the core today;
- `foundation` and `std` are checked once and serve every build, so they could never use the fact;
- a function without a check would compile for one `--target-cpu` and be refused for another.

## Design

```
use foundation::arch::x86_64::{Has, Popcnt, has_popcnt, popcnt};

fn ones(x: u64) -> u64 needs(@Has(Popcnt)) {
    asm x86_64 [rcx = x] { popcnt(&mut rax, rcx); rax.get() }
}

fn start(x: u64) -> u64 needs(&Abort) {
    if !has_popcnt() { abort!(); }
    ones(x)                       // accept: what follows the check knows `Has(Popcnt)`
}

fn unchecked(x: u64) -> u64 {
    ones(x)                       // reject, for every CPU that the program is built for
}
```

A proof found once is passed on by `needs`, so a program for one kind of CPU checks at its start and nowhere
else. A program for every CPU has the check where it picks between two versions, as before.

| The build | What `has_popcnt()` costs |
|---|---|
| for CPUs that all have `popcnt` | nothing: it is `true`, and an optimized build leaves out the `if` and the branch for `false` |
| for others | the first call of a run asks the CPU about all features. Each later call is a load and a branch |

The constant is put in when the code of a program is generated, and not by a `cfg!` in `foundation`, which does not
see the program's target. It changes no proof: the contract stays `gives(@(r ==> Has(Popcnt)))`.

RFC 0121 also had proofs lead from a feature to those that it includes, such as from AVX2 to AVX. That too needs an
axiom, or a step of search of its own. Instead `has_avx2()` gives `Has(Avx2) && Has(Avx)`, and is `true` only where
both are there. A function that uses instructions of both lists both in its `needs`.

`Has(Sse2)` follows the same rule, though every x86-64 CPU has SSE2. That matters little: an instruction that every
CPU of its architecture has asks for no `Has` at all.

## Rules

| Rule | Examples |
|---|---|
| `asm.exact` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/carry-lost.reject.json` |
| `asm.arch.has` | `litmus-packages/asm-code/feature-checked-once.accept.json`, `litmus-packages/asm-code/feature-tested.accept.json`, `litmus-packages/asm-code/feature-denied.reject.json`, `litmus-packages/asm-code/feature-of-the-build.reject.json` |

`asm.exact` itself stays as it is: the list of revised rules that follows it loses the line of `logic.hole.fact`. One
example of RFC 0121 that was accepted is rejected now:
`litmus-packages/asm-code/feature-of-the-build.reject.json`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | `Has(F)` comes only from the scope. The revision of `logic.hole.fact` in RFC 0121 goes. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | A call of `has_f()` is the constant `true` where the target has the feature. |
| Modules, compilation and caching | What proves `Has(F)` no longer depends on `--target-cpu`. |
| C interoperability | None. |
| Diagnostics | An instruction without its proof is reported with `Has(F)`, and the help names the check. |
| Trust model and Lean model | No axiom is added. Trusted as in RFC 0121: `has_f()` answers for every CPU that the program runs on, now with the constant. |

## Alternatives

**Let the core read the target's features.** Code for one kind of CPU would need no check at all. It costs an axiom
and a table of features in the trusted core and its Lean model, and there would be two ways to learn one thing.

**Let `if cfg!(target_feature = "popcnt")` prove it.** The compiler would have to know that this one predicate gives a
fact, and the test would be `false` on a CPU that has the feature when the build doesn't promise it.
`has_popcnt()` covers both.

## Prior art

Rust's `is_x86_feature_detected!` is also a constant where the build enables the feature, but it proves nothing: the
call that follows is `unsafe`. A function with `#[target_feature]` may call another one safely if it has the same
features itself, much like `needs(@Has(F))` here.

## Unresolved questions

None. `has_f()` is built once `foundation` has atomics, in which it keeps the answers.

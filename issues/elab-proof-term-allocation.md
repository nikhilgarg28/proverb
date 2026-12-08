# Elaboration's proof terms are owned trees, and allocation dominates the stage

- **Kind:** task
- **Status:** open
- **Rules:** none (compile time, `design/performance.md`)

## Task

`proverb_core::proof_kernel::Term` is a tree of `Box`es whose constants
carry a `String` name. Elaboration's logic path clones, shifts and drops
these trees as it builds contracts and proofs. `design/performance.md`
asks that terms and types be interned; the core checker's own terms are,
and these are not.

Measured on the `elab` stage of `cargo xtask bench-gate` (every litmus
program, twenty copies, one thread, instructions under callgrind):

| | Instructions | Of which `malloc`, `free` and their helpers |
|---|---|---|
| `main` at 715732c | 732.7M | 254M (35%) |
| With `Option`, `Result` and `std::mem` bodies (pull request 112) | 941.7M | 379M (40%) |

Of the 209M added, 125M is allocation. The new work is the proof of four
`std` function bodies against their contracts
(`logic::control_sequence::prove_steps`, called four times, 148M
inclusive). Three take about 0.1 ms each. The fourth, `Option::get`
(`match &self { Some(x) => x, None => unreachable(_) }` against
`gives(@(self === Option<T>::Some(r)))`), takes 25 ms: three calls of
`Context::proof` cost about 21M instructions each.

Done when:

- the terms elaboration builds are shared or interned, so that a clone is
  a reference and a shift or substitution allocates only what changes;
- the proof of `Option::get`'s body is explained: either its search is
  doing avoidable work, or its cost is shown to be the proof's size;
- the `elab` stage's instruction count is recorded before and after.

Smaller things seen in the same profile, none of which changes the total
much: `typed_postcondition::join::shifted` and `loops` shift a term by one
`n` times where one pass by `n` would do, and the core and elaboration
each have their own shift.

## Log

### 2026-12-08, raised from the profile of pull request 112

The owner asked for one profile of the 32% rise in the `elab` stage and
for any easy win to be taken. The profile found no change local to that
pull request that would lower it: the rise is new proofs, and their cost
is mostly allocation of terms. The pull request carries the
`compile-time-change` label on that basis.

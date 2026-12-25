# RFC 0135: `needs` and `gives` behave as parameters and results

- **Status:** draft
- **Issue:** issues/contracts-differ-from-parameters.md
- **Supersedes:** none

## Summary

The owner decided on 2026-12-25 that `needs` and `gives` are sugar for a longer parameter and result
list, and that `Fungible` is the only extra requirement on an entry
([decision](../decisions/needs-gives-are-sugar.md)). Six rules differed. The owner answered each of
them the same day, and this RFC gives the rules for the answers:

1. A block, an `if` and a `match` hand on what their last call gives.
2. `final!` is allowed in the type of a result.
3. A result list may hold places and owned values together.
4. A function with entries has a function pointer, whose type lists them as parameters and results.
5. An entry has no condition.
6. `main` stays the exception: it takes the root permissions only in `needs`, because it is where
   many of them originate.

The rules are in [chapter 135](../../spec/135-proposed-contracts-as-parameters.md). None is built. The
examples were run through today's compiler, which refuses the accepted ones for the reasons this RFC
removes.

## Motivation

A program should be able to move a value between the two forms without other changes. Today it cannot:

```
fn f(t: Ticket) -> (u32, Ticket) { (1, t) }
let r = { f(t) };                          // accept: `r` holds the ticket

fn f(t: Ticket) -> u32 gives(Ticket) { 1 }
let r = { f(t) };                          // P0311 today: the ticket would be discarded
```

So the choice of a form, which should be one of convenience, decides where a call may stand, what its
proofs may say and whether the function has an address.

## Design

**Blocks (`fn.contract.tail`).** The entries go where the value goes. A call that is not the last
expression keeps its entries in the block, so a program can still end a permission early by putting the
call in a statement. The branches of an `if` have to agree, because a `let` after it gives each entry
one name and one type. When they do not agree, nothing new happens, so a program whose branches give
different facts is still accepted.

A given value that is dropped at the end of an inner block today is dropped at the end of the outer
one instead. For an erased permission this has no effect at run time. For a type that implements
`Drop`, the drop runs later.

**`final!` in a result (`fn.contract.final`).** A result is known when the function returns, which is
when `final!` has its value. A parameter is not, so there it stays an error.

**Places beside values (`fn.accessor.mixed`).** Accessors already return a place with proofs, as
entries of `gives`. The rule lets the same proofs stand in the result list, and lets a value that is
not a proof stand in either. The owned part is the caller's at once. It cannot carry a borrow, since a
value never does, so nothing about it depends on the access.

*What it costs in the core.* Proofs and other logical parts cost nothing: a core accessor has `gives`
entries already, and elaboration moves the part there. An owned part needs one new component in the
core's result and in the two statements that produce and use it. In today's sources the affected forms are named
on about 50 lines of the Lean model, in 9 files, and about 45 lines of the compiler, in 15 files.
Most only pass the component on. The rules with new content are the return of an accessor, which also
moves one operand out, and the hold of its call, which also declares one local. Both exist for owned
results. Nothing new is trusted.

**Function pointers (`fn.pointer.from`).** Parameters are already passed in this order, so a function
with only `needs` entries has its own address. With `gives` entries the pointer's result is one flat
list, and the compiler may have to make a small function that builds it. Pointers are not compared, so
no program can tell. A proof about a parameter, `needs(@(x < 10))`, still leaves a function without a
pointer: the pointer type cannot say it.

**`main` (`fn.contract.sugar`).** Nothing changes. `fn main(a: Abort)` stays refused when the program is
built (P0902), and `fn main() needs(a: Abort)` is the way to write it.

**Conditions (`syntax.fn`).** `gives(T if c)` had no counterpart in a result, and was never built.
`Option<T>` says it, and a `match` on the `Option` tells the caller which case it has.

## Rules

| Rule | Examples |
|---|---|
| `fn.contract.sugar` | `litmus-packages/contracts-as-parameters/same-meaning.accept.json`, `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/entry-not-fungible.reject.json` |
| `fn.contract.tail` | `litmus-packages/contracts-as-parameters/block-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/entry-about-a-local.reject.json`, `litmus-packages/contracts-as-parameters/statement-gives-nothing-outside.reject.json` |
| `fn.contract.tail.branches` | `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/match-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/fact-named-through-if.accept.json`, `litmus-packages/contracts-as-parameters/last-branches-end-the-function.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json`, `litmus-packages/contracts-as-parameters/branches-differ-in-type.reject.json` |
| `fn.contract.explicit` | `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json` |
| `fn.contract.final` | `litmus-packages/contracts-as-parameters/final-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-in-result-false.reject.json`, `litmus-packages/contracts-as-parameters/final-in-parameter.reject.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `fn.contract.release` | `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json`, `litmus-packages/contracts-as-parameters/release-proof-in-result.accept.json` |
| `fn.contract.modes` | `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.result.logical` | `litmus-packages/contracts-as-parameters/logical-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor` | `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor.final` | `litmus-packages/contracts-as-parameters/release-proof-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `fn.accessor.yield` | `litmus-packages/contracts-as-parameters/proof-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `fn.accessor.one` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor.mixed` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/proof-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `fn.pointer.from` | `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-without-the-entry.reject.json`, `litmus-packages/contracts-as-parameters/pointer-entry-about-a-parameter.reject.json` |
| `syntax.fn` | `litmus-packages/contracts-as-parameters/maybe-given.accept.json`, `litmus-packages/contracts-as-parameters/entry-with-a-condition.reject.json` |
| `core.syntax.functions` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.syntax.statements` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.check.accessor` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `core.check.return` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |

`litmus/fn-result/key-beside-place.reject.prvb`, a logical value beside a place, becomes an accepted
example. The build that accepts the program changes it.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More functions have a pointer type. An implementation still repeats its trait's signature as it is written. |
| Contracts, logic and proofs | A proof about `final!` may be a result. Facts of branches that differ stay as they are today. |
| Ownership and permissions | A given linear value may cross the end of a block. An entry of `gives` may be a borrow. |
| Erasure and runtime behavior | A mixed result is returned as the addresses of its places and its owned value. A given value with a `Drop` may be dropped later than today. |
| Modules, compilation and caching | None. Whether an `if` hands entries on is known from the types of its last calls. |
| C interoperability | None. An `extern fn` still returns one value. |
| Diagnostics | P0201 on `let r # h = if ..` names the branch that differs. P0211 on a mixed result goes, and is given for keeping one whole. P0226 names the entry that the pointer type leaves out. |
| Trust model and Lean model | No new trust. The core's result, `return places` and `hold` change in the Lean model first. |
| `using` blocks | A permission whose type names the key stays in the block, where the exit takes it (`ops.using.deed`). An empty place of the block is filled before anything leaves. |
| Closures (RFCs 0123 and 0133) | None. A closure's type still has no contract. |
| Register results (RFC 0129) | A mixed result is a tuple of addresses and values, and follows its rules. |

## Alternatives

- **Keep the differences and document them.** Then `needs` and `gives` are a feature of their own, with
  rules of their own to learn.
- **Hand entries on only when a `let` names them.** An unnamed permission would then be lost silently,
  which is the case that is hardest to see today.
- **Require branches to agree.** This would refuse programs whose branches give different facts.
- **Contracts on pointer and closure types.** They would be sugar as well, and can be added later. A
  pointer could then also state a proof about its parameters, which needs a richer pointer type.
- **Return a place and a value through two functions,** as P0211 suggests today. The two calls then
  have to prove again that they speak of the same thing.

## Prior art

Rust returns a reference in a tuple with other values, because its references are values. ATS passes
proofs as further arguments and results of a function, separated by a bar, and they are ordinary
components of its type.

## Unresolved questions

None for the owner. The order of the builds: `final!` in results, function pointers, blocks, and then
mixed results, in the Lean model first. Each is verified by its examples here, run by the compiler's
tests.

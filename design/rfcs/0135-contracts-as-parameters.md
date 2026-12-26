# RFC 0135: `needs` and `gives` behave as parameters and results

- **Status:** accepted
- **Issue:** issues/contracts-differ-from-parameters.md
- **Supersedes:** none

## Summary

The owner decided on 2026-12-25 that `needs` and `gives` are sugar for a longer parameter and result list,
and that `Fungible` is the only extra requirement on an entry
([decision](../decisions/needs-gives-are-sugar.md)). Six rules differed. The owner answered each of them the
same day, and this RFC gives the rules for the answers:

1. A block, an `if` and a `match` hand on what their last call gives.
2. `final!` is allowed in the type of a result.
3. A result list may hold places and owned values together.
4. A function with entries has a function pointer, whose type has the same `needs` and `gives`.
5. An entry has no condition.
6. `main` stays the exception: it takes the root permissions only in `needs`, because it is where many of
   them originate.

The rules are in [chapter 135](../../spec/135-proposed-contracts-as-parameters.md). None is built. The
examples were run through today's compiler. It accepts `same-meaning` and `facts-cross-as-today`, which
guard what must not change. It refuses the other accepted ones, for the reasons this RFC removes or for a
part of an accepted rule that is not built yet, such as `#` after an expression that is not a call.

The two forms are to be consistent, and not interchangeable. With `fn f(a: A) needs(b: B)`, `f(a, b)` stays an
error, and so does `f(a) # (b)` with `fn f(a: A, b: B)`.

## Motivation

A program should be able to move a value between the two forms without other changes. Today it cannot:

```
fn f(t: Ticket) -> (u32, Ticket) { (1, t) }
let r = { f(t) };                          // accept: `r` holds the ticket

fn f(t: Ticket) -> u32 gives(Ticket) { 1 }
let r = { f(t) };                          // P0311 today: the ticket would be discarded
```

So the choice of a form, which should be one of convenience, decides where a call may stand, what its proofs
may say and whether the function has an address.

## Design

**Blocks (`fn.contract.tail`).** The entries go where the value goes. A call that is not the last expression
keeps its entries in the block, so a program can still end a permission early by putting the call in a
statement. The branches of an `if` have to agree, because a `let` after it gives each entry one name and one
type. When they do not agree, nothing new happens, so a program whose branches give different facts is still
accepted. Proofs and permissions are compared apart, so that a callee may state one more fact without taking
a permission from its callers. A borrowed entry stays inside, because the two branches would hold different
places.

A given value that is dropped at the end of an inner block today is dropped at the end of the outer one
instead. For an erased permission this has no effect at run time. For a type that implements `Drop`, the
drop runs later.

**`final!` in a result (`fn.contract.final`).** A result is known when the function returns, which is when
`final!` has its value. A parameter is not, so there it stays an error. It is allowed only in a part that is
itself a proof or a permission, which the caller has when the access ends. In `Option<@(final!(x) === 3)>`
beside the place `x`, the caller would own the `Option` before it has written `x`, and could take a false
fact out of it.

**Places beside values (`fn.accessor.mixed`).** Accessors already return a place with proofs, as entries of
`gives`. The rule lets the same proofs stand in the result list, and lets a value that is not a proof stand
in either. The owned part is the caller's at once. It cannot carry a borrow, since a value never does. Its
type may speak of what the place held at the call, which stays true.

A name for the place needs `= &mut f(..)`, as it does for an accessor with one result. A bare `let` reads
the place, so `let (x, h) = first(&p)` has a copy in `x` and a true fact about it in `h`. A proof about
`final!` that a `let` names beside an alias ends with the block, where the access ends too. It helps as an
unnamed fact.

*What it costs in the core.* A proof costs nothing: a core accessor has `gives` entries already, and
elaboration moves the part there. Another logical part lifts a limit, since only accessors had no logical
results. An owned part needs one new component in the core's result and in the two statements that produce
and use it. In today's sources the affected forms are named on about 50 lines of the Lean model, in 9 files,
and about 45 lines of the compiler, in 15 files. Most only pass the component on. The rules with new content
are the return of an accessor, which also moves one operand out, and the hold of its call, which also
declares one local. Both exist for owned results. Nothing new is trusted.

**Function pointers (`fn.pointer`).** A pointer type gets the two blocks that a signature has, and a call
through it is written as the call of the function: `t(1) # (&a)`. The owner chose this over a pointer type that
lists the entries as parameters, called `t(1, &a)`, so that pointers are no special case
([decision](../decisions/pointer-types-have-contracts.md)). In the core nothing is
new. The entries are the last parameters and results of the core's pointer type, and since the core's address is of
a function with no contract, the compiler makes a small function that calls the named one. It may leave it
out where the two have the same machine code. Pointers are not compared, so no program can tell. A proof
about a parameter, `needs(@(x < 10))`, still leaves a function without a pointer, because the parameters of a
pointer type have no names.

**`main` (`fn.contract.sugar`).** Nothing changes. `fn main(a: Abort)` stays refused when the program is
built (P0902), and `fn main() needs(a: Abort)` is the way to write it.

**Conditions (`syntax.fn`).** `gives(T if c)` had no counterpart in a result, and was never built. The form
goes from the grammar, which also gets the `mut` on an entry that the parser has already. `Option<T>` says
it, and a `match` on the `Option` tells the caller which case it has.

## Rules

| Rule | Examples |
|---|---|
| `fn.contract.sugar` | `litmus-packages/contracts-as-parameters/same-meaning.accept.json`, `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/entry-not-fungible.reject.json`, `litmus-packages/contracts-as-parameters/entry-passed-as-argument.reject.json`, `litmus-packages/contracts-as-parameters/parameter-passed-as-entry.reject.json` |
| `fn.contract.tail` | `litmus-packages/contracts-as-parameters/block-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/entry-about-a-local.reject.json`, `litmus-packages/contracts-as-parameters/statement-gives-nothing-outside.reject.json`, `litmus-packages/contracts-as-parameters/facts-cross-as-today.accept.json`, `litmus-packages/contracts-as-parameters/borrowed-entry-through-if.reject.json` |
| `fn.contract.tail.branches` | `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/match-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/fact-named-through-if.accept.json`, `litmus-packages/contracts-as-parameters/last-branches-end-the-function.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json`, `litmus-packages/contracts-as-parameters/branches-differ-in-type.reject.json`, `litmus-packages/contracts-as-parameters/facts-cross-as-today.accept.json`, `litmus-packages/contracts-as-parameters/permission-beside-other-facts.accept.json` |
| `fn.contract.explicit` | `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json` |
| `fn.contract.final` | `litmus-packages/contracts-as-parameters/final-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-in-result-false.reject.json`, `litmus-packages/contracts-as-parameters/final-in-parameter.reject.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json`, `litmus-packages/contracts-as-parameters/final-inside-another-type.reject.json` |
| `fn.contract.release` | `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json`, `litmus-packages/contracts-as-parameters/release-proof-in-result.accept.json` |
| `fn.contract.modes` | `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.result.logical` | `litmus-packages/contracts-as-parameters/logical-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor` | `litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor.final` | `litmus-packages/contracts-as-parameters/release-proof-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `fn.accessor.yield` | `litmus-packages/contracts-as-parameters/proof-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `fn.accessor.one` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `fn.accessor.mixed` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/proof-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json`, `litmus-packages/contracts-as-parameters/parent-written-while-held.reject.json`, `litmus-packages/contracts-as-parameters/part-picked-loses-a-linear-part.reject.json` |
| `fn.pointer` | `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-with-a-proof-about-the-result.accept.json`, `litmus-packages/contracts-as-parameters/pointer-entry-as-parameter.reject.json` |
| `fn.pointer.from` | `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-with-a-proof-about-the-result.accept.json`, `litmus-packages/contracts-as-parameters/pointer-without-the-entry.reject.json`, `litmus-packages/contracts-as-parameters/pointer-entry-as-parameter.reject.json`, `litmus-packages/contracts-as-parameters/pointer-entry-about-a-parameter.reject.json` |
| `fn.pointer.call` | `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-entry-passed-as-argument.reject.json` |
| `fn.pointer.closure` | `litmus-packages/contracts-as-parameters/pointer-as-closure.accept.json`, `litmus-packages/contracts-as-parameters/pointer-with-a-contract-as-closure.reject.json` |
| `syntax.type` | `litmus-packages/contracts-as-parameters/contract-after-a-pointer-result.reject.json`, `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-contract-in-a-result.accept.json` |
| `syntax.fn` | `litmus-packages/contracts-as-parameters/same-meaning.accept.json`, `litmus-packages/contracts-as-parameters/entry-with-a-condition.reject.json` |
| `core.syntax.functions` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.syntax.statements` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.check.accessor` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `core.check.return` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `types.tuple.dependent` | `litmus-packages/contracts-as-parameters/final-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-inside-another-type.reject.json` |
| `fn.accessor.origin` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `values.alias.tuple` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/parent-written-while-held.reject.json` |
| `core.check.accessor-def` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.check.accessor.pass` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/owned-part-from-a-parent.reject.json` |
| `core.check.release` | `litmus-packages/contracts-as-parameters/release-proof-in-result.accept.json`, `litmus-packages/contracts-as-parameters/final-of-a-place-early.reject.json` |
| `core.check.call` | `litmus-packages/contracts-as-parameters/logical-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/mixed-kept-whole.reject.json` |
| `core.check.fn-address` | `litmus-packages/contracts-as-parameters/pointer-to-entries.accept.json`, `litmus-packages/contracts-as-parameters/pointer-without-the-entry.reject.json` |
| `elab.table` | `litmus-packages/contracts-as-parameters/if-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json` |
| `elab.join` | `litmus-packages/contracts-as-parameters/match-passes-on.accept.json`, `litmus-packages/contracts-as-parameters/branches-differ.reject.json` |
| `elab.accessor-extent` | `litmus-packages/contracts-as-parameters/value-beside-a-place.accept.json`, `litmus-packages/contracts-as-parameters/parent-written-while-held.reject.json` |

Six decided examples change, in the builds that change the compiler:

- `litmus/fn-result/key-beside-place.reject.prvb`, a logical value beside a place, becomes an accepted
  example.
- `litmus/fn-contract/let-names-no-operation.reject.prvb` expects P0201 on six lines. The one with a block,
  `let g # _h = { same(e) };`, moves to an accepted example. The one with an `if` stays rejected, because its
  branches give proofs of different propositions, and its message says so. The other four stay.
- `litmus/values-match/guard-on-typed-contract.reject.prvb` and its variants 2 and 3 have a condition on an
  entry. They expect P0017 in place of P0300.
- `litmus-packages/surface-grammar/derive-on-model.accept.json` has one too. It writes
  `@(result ==> model!(p) == model!(q))` instead.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More functions have a pointer type, and a pointer type may have a contract. An implementation still repeats its trait's signature as it is written. |
| Contracts, logic and proofs | A proof about `final!` may be a result. Facts of branches that differ stay as they are today. |
| Ownership and permissions | A given linear value may cross the end of a block. An entry of `gives` may be a borrow. |
| Erasure and runtime behavior | A mixed result is returned as the addresses of its places and its owned value. A given value with a `Drop` may be dropped later than today. |
| Modules, compilation and caching | None. Whether an `if` hands entries on is known from the types of its last calls. |
| C interoperability | None. An `extern fn` still returns one value. |
| Diagnostics | P0201 on `let r # h = if ..` names the branch that differs. P0211 on a mixed result goes, and is given for keeping one whole. Where branches differ and a permission stays inside, a later error about the missing permission points at the `if`. P0226 names the entry in which the function and the pointer type differ. |
| Trust model and Lean model | No new trust. The core's result, `return places` and `hold` change in the Lean model first. |
| `using` blocks | An entry whose type names the key stays in the block, and an empty place of the block takes its permission first. |
| Closures (RFCs 0123 and 0133) | None. RFC 0133 gives a closure its own `needs`, and a closure type still has no contract. As RFC 0133 has it, a closure with entries does not become a function pointer. A function or a pointer with a contract is not passed as a closure. |
| Register results (RFC 0129) | A mixed result is a tuple of addresses and values, and follows its rules. |

## Alternatives

- **Keep the differences and document them.** Then `needs` and `gives` are a feature of their own, with
  rules of their own to learn.
- **Hand entries on only when a `let` names them.** An unnamed permission would then be lost in
  every block, and not only where branches differ.
- **Require branches to agree.** This is what the types of returned tuples do. It would refuse programs whose
  branches give different facts, and those that drop a permission in one branch on purpose. The owner chose
  to drop it ([decision](../decisions/differing-branches-drop-permissions.md)).
- **List the entries of a pointer type as parameters and results.** This needs no new syntax. A
  function with `needs` would then be called in one way by its name and in another through a pointer.
- **Names for the parameters of a pointer type.** A pointer could then state a proof about a parameter.
  This can be added later.
- **Contracts on closure types.** Not part of this RFC. RFC 0123 has a closure list what it uses, and
  RFC 0133 gives a closure its own `needs`.
- **Treat functions and closures with entries alike.** RFC 0133 lets a closure with entries be
  passed for a parameter of type `|A| -> R`, and the call that passes it finds the entries. A function
  with entries could be passed in the same way, and a closure that captures nothing and has entries could
  become a pointer whose type has them. Both only accept more programs, so they can be added later.
- **Return a place and a value through two functions,** as P0211 suggests today. The two calls then
  have to prove again that they speak of the same thing.

## Prior art

Rust returns a reference in a tuple with other values, because its references are values. ATS passes proofs
as further arguments and results of a function, separated by a bar, and they are ordinary components of its
type.

## Unresolved questions

None for the owner. The order of the builds: `final!` in results, function pointers, blocks, and then mixed
results, in the Lean model first. Each is verified by its examples here, run by the compiler's tests.
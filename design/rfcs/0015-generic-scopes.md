# RFC 0015: Generic scopes and call-scoped authority

- **Status:** draft
- **Issue:** issues/generic-scope-dispatch.md
- **Supersedes:** none

## Summary

A `using` statement or expression selects ordinary checked `Scope` hooks.
The descriptor has a block-long hold. Each hook borrows its shared and
exclusive authority for one call. The entry's token stays pinned until the
matching exit consumes it. Grouped operands have separate holds, keys and
tokens. The syntax reads `using scope as pattern`, and the pattern can be
omitted.

This reconciles [the end-to-end design in #35](https://github.com/nikhilgarg28/proverb/pull/35)
and [the authority companion in #58](https://github.com/nikhilgarg28/proverb/pull/58)
with the accepted generic Core and the permission contracts in RFC 0003.
The code-organization decisions in RFC 0006 remain in that accepted record.
The cases in this RFC are paper cases, with parser-pending forms marked.

## Motivation

A measuring scope can borrow clock access and a reporting permission at
entry, release those borrows into an ordinary body, and borrow them again
on exit. For a generic client, all the required authority appears in the
selected `Scope` contract. The body can use the authority, and the exit
checker detects when a branch consumed it without returning a replacement.

```proverb
let mut value = 5u32;
using value.lend_mut() as mut r { *r = 42u32; }
```

A client that only needs hook effects can write `using timer;`. A group
such as `using (timer, report) as (t, r) { ... }` gives each operand its
own entry and calls the two exits in reverse order.

## Design

The proposed text is [chapter 23](../../spec/23-proposed-generic-scopes.md).
`using` first resolves its operand as a place. The implemented trait and
its associated requirements identify the entry and exit declarations.
In generic code, the bound carries that identity until the implementation
is selected. The Core and erasure paths preserve it through dictionaries
and specialization. Scope hook calls are available only through this
protocol.

`Needs` and `NeedsMut` are ordinary associated permission types. Both
hooks borrow them in their declared modes, and each call checks the
current path's permissions. Nonempty tuple authority under `&mut` is an
exclusive borrow of one tuple place. Omitted unit arguments use RFC 0003's
ordinary synthesis rule and remain checked arguments. The exit call
supplies its receiver and exact pinned token before it looks up either
omitted permission. The requirements are single types. If an ordinary
call explicitly supplies a tuple place, the existing tuple-place rules
apply.

`using e;` lasts to the enclosing block, and `using e { body }` lasts to
the end of `body`. In both forms `as` introduces an optional binding.
Parenthesize a cast in the head when its `as` would otherwise start the
binding. `using e as (k, r)` names one scope's key and inside value. In
`using (a, b) as (x, y)`, the top-level tuple head instead matches one
pattern per scope. Bindings from the group are available after entry of
all its operands. While evaluating a later operand, an earlier group's
name is unavailable and any outer binding of that name is still visible.
Returning while evaluating a later operand drops the entered prefix's
inside results and runs their exits in reverse cleanup order.

The compiler needs a scope boundary and checked holds. It selects
`Lend` and `LendMut` through ordinary method resolution and uses validated
primitive declarations for runtime operations that require them. The
owner's E8 decision in #35 requires explicit trust marking. This design
adds no trusted primitive. E9 governs mutable binding of a yielded
reference. The freshness of a lifetime key follows the `New` contract on
each execution. Other scope keys carry their declared contracts.
Distinct entry bindings and pins establish which token goes with each
hold. They do not establish inequality between the key values. Erasure keeps entry and exit effects even when the argument, token
or result has no runtime representation.

## Rules

| Rule | Examples |
|---|---|
| `ops.using.binding` | `litmus-packages/scope-needs/binding-scope.reject.json`, `litmus-packages/scope-needs/empty.accept.json`, `litmus-packages/scope-needs/without-binding.accept.json` |
| `ops.using.block` | `litmus-packages/scope-needs/without-binding.accept.json`, `litmus-packages/scope-needs/binding-scope.reject.json` |
| `ops.using.group` | `litmus-packages/scope-needs/group-arity.reject.json`, `litmus-packages/scope-needs/group-early-entry.accept.json`, `litmus-packages/scope-needs/group-order.accept.json`, `litmus-packages/scope-needs/group-overlap.reject.json` |
| `ops.using.pattern` | `litmus-packages/scope-needs/group-order.accept.json`, `litmus-packages/scope-needs/group-arity.reject.json` |
| `ops.using.order` | `litmus-packages/scope-needs/group-order.accept.json`, `litmus-packages/scope-needs/group-overlap.reject.json` |
| `ops.using.key` | `litmus-packages/scope-needs/name-lifetime-key.accept.json`, `litmus-packages/scope-needs/key-outside-body.reject.json` |
| `ops.using.needs` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/break.accept.json`, `litmus-packages/scope-needs/continue.accept.json`, `litmus-packages/scope-needs/empty-call.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/entry-shared.reject.json`, `litmus-packages/scope-needs/exit-missing.reject.json`, `litmus-packages/scope-needs/exit-present.accept.json`, `litmus-packages/scope-needs/exit-return.accept.json`, `litmus-packages/scope-needs/exit-return.reject.json`, `litmus-packages/scope-needs/indexed-need.accept.json`, `litmus-packages/scope-needs/indexed-need.reject.json`, `litmus-packages/scope-needs/mutable-tuple.accept.json`, `litmus-packages/scope-needs/nested.accept.json`, `litmus-packages/scope-needs/propagate.accept.json`, `litmus-packages/scope-needs/returned-provider.accept.json`, `litmus-packages/scope-needs/same-type-choice.accept.json` |
| `ops.using.storage` | `litmus-packages/scope-needs/group-overlap.reject.json`, `litmus-packages/scope-needs/lending-held.reject.json`, `litmus-packages/scope-needs/receiver-stable.reject.json`, `litmus-packages/scope-needs/separate-storage.accept.json` |
| `ops.using.token` | `litmus-packages/scope-needs/exit-present.accept.json`, `litmus-packages/scope-needs/pinned-token-ordinary-call.reject.json` |
| `ops.using` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `core.syntax.statements` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `core.check.enter` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/entry-shared.reject.json`, `litmus-packages/scope-needs/nested.accept.json` |
| `core.check.enter.token` | `litmus-packages/scope-needs/exit-missing.reject.json`, `litmus-packages/scope-needs/exit-present.accept.json` |
| `elab.table` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `elab.hold` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/break.accept.json`, `litmus-packages/scope-needs/continue.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/exit-missing.reject.json`, `litmus-packages/scope-needs/exit-return.accept.json`, `litmus-packages/scope-needs/exit-return.reject.json`, `litmus-packages/scope-needs/group-early-entry.accept.json`, `litmus-packages/scope-needs/propagate.accept.json` |
| `life.lend` | `litmus-packages/scope-needs/empty.accept.json`, `litmus-packages/scope-needs/group-overlap.reject.json`, `litmus-packages/scope-needs/lending-held.reject.json` |
| `perm.tuple.mut` | `litmus-packages/scope-needs/mutable-tuple.accept.json`, `litmus-packages/scope-needs/tuple-needs-individual.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The selected scope supplies the inside type and both authority types. Keep ordinary associated-type class defaults. |
| Contracts, logic and proofs | Hooks have ordinary checked requirements and guarantees. A local key remains lexical. |
| Ownership and permissions | The descriptor hold and token pinning outlive each call's authority borrows. |
| Erasure and runtime behavior | Authority erases using the ordinary rules. Runtime hook calls preserve their effects and cleanup order. |
| Modules, compilation and caching | Ordinary declaration identity, contract dependencies, dictionaries and release specialization apply. |
| C interoperability | Existing foreign entry restrictions apply. |
| Diagnostics | Name the absent authority at its failing entry or cleanup edge, and report a moved or aliased place at its source. |
| Trust model and Lean model | No new authority assumed. Add generic hook checking and cleanup cases to the model ahead of Rust Core. |

## Alternatives

An assignment-shaped header can express a binding and group today. The
new order makes the descriptor primary and makes omission of the binding
explicit in the grammar. A tuple implementation of `Scope` would need to
represent all its keys, pinned tokens and call requirements as a composite
contract. The `using` group checks each operand's actual scope instead.
Holding authority across the body would prevent the body from reusing it.
An associated contract clause with an arbitrary list would require a
separate generic feature. This RFC uses two ordinary types.

## Prior art

The older Proverb design in [#35](https://github.com/nikhilgarg28/proverb/pull/35)
compares lexical scopes, RAII, `defer` and explicit release. This RFC keeps
Proverb's lexical scope with checked entry and exit contracts.

## Unresolved questions

The owner scheduled [explicit borrow modes](../../issues/scope-hook-receiver-mode.md)
as the foundation for a shared or exclusive associated receiver mode on
`Scope`. The grammar and abstract borrow checking rules remain open.
The mutability marker in an inside binding only affects that binding.

A scope whose exit produces a value remains
[separate work](../../issues/scope-exit-value.md). Variadic authority is
outside this design. RFC 0002 decides local `?` destinations. This design
uses the same cleanup rule for any propagation that crosses a scope.

The current syntax inventory includes 16 decided source files containing
assignment-form `using` headers, including the lifetime, closure,
generic-instance and scope suites. Migrate those headers with the parser
build after approval, preserving their verdicts, error marks and runtime
expectations. The package cases here are paper tests. The
[build issue](../../issues/generic-scope-dispatch.md) orders independent
model checks, Core checking, the frontend, and executable validation.

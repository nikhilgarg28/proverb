# RFC 0079: Owner decisions for retiring the old compiler (M1)

- **Status:** accepted
- **Issue:** issues/m1-owner-decisions.md
- **Supersedes:** none

## Summary

To make the Chapter 13 compiler the only one (milestone M1, PR #242), the
owner settled twelve questions on 2026-12-15. Several change what the
specification says a program means. PR #242 builds them; this RFC states
them as rules:

- **Decision 1**: the condition of a logical `if` is a `bool`; a proposition
  is decided explicitly with the built-in form `decide!` (`logic.if`,
  `logic.decide`).
- **Decision 4**: a runtime type parameter appears in a logical signature as
  its model, `ModelOf<T>`; a bare `T` needs a `Logical` class
  (`logic.fn.model`).
- **Decision 7**: a statement that control flow cannot reach is an error
  everywhere (`ops.reachable`).
- **Decision 5**: the C type names are aliases in `std::ffi`, and the header
  check spells them as C does (`trust.import.types`). The owner chose the
  module on 2026-12-16.
- **Decision 9**: a borrowed pattern binding is read with ordinary place
  syntax; Chapter 31's examples drop their `*`.

The examples of Chapters 5, 10, 11 and 41 that wrote a proposition as a
logical condition are rewritten with `decide!`.

## Motivation

The old compiler and Chapter 13 disagreed on these programs, and the
specification did not decide between them:

- `if n === 0` in logic was lowered implicitly to a decider. That ties
  boolean elimination to deciding a proposition without anything in the
  source to say so (026921).
- `logic fn f<T: Copy>(x: T) -> T` read a runtime `T` as a logical type
  (5ec2aa). Every runtime value can be observed through its model, so the
  bound neither suffices nor is needed.
- `{ return x; x }` typed and ran, and proofs after a terminator were
  accepted.
- A C header could not be matched exactly. The C names had no declaration,
  `i64` is `int64_t`, which is `long` on the target, and `u8` is not `char`.

## Design

The rules are as written in the chapters, in the table below. Each states
the owner's decision; the examples are the decided outcomes.

`decide!` covers the propositions that the prelude can already decide:

- order and equality comparisons of numbers;
- `===` and `==` of `bool`s;
- the connectives over those.

It lowers to the prelude's deciders and adds no trust. General user-defined
decidability is deferred (decision 1).

Reachability uses only the written control flow: the typer's `!`. Nothing is
constant folded, so `while true { }` can finish (decision 7).

The C type names follow the selected target, as Rust's `core::ffi` does. A
target is named by its triple, `arch-vendor-os[-env]`, and the triple
decides the sign of `char` and the width of `long`: `char` is unsigned on
aarch64, arm, PowerPC, RISC-V and s390x except on Apple and Windows
targets, and `long` is 32 bits on Windows and on 32-bit targets. An
architecture the compiler does not know is an error, not a guess. The
header probe asserts that the target's C compiler has the same `char` and
`long`, so a target and a C toolchain that disagree are caught at check
(owner decision, 12-16).

Core records which associated types a trait declares Copy, so a projection
of one is Copy in Core as `gen.assoc.copy` already says at the surface, and
an implementation's type for it must be Copy (`core.check.trait`).

A rewrite's two terms are evaluated the same way as the propositions it
compares, before `t` is looked for in them (`logic.rewrite.compare`).
Otherwise a rewrite whose `t` is not already evaluated, such as
`identity(0 + 1)` or a `let`-bound name, would silently never match
(owner decision, 12-16).

In an import block, `const` marks a pointer to a `const` value, one
pointer level at a time (`const Ptr<c_char>` is `const char *`). It only
changes the C spelling the header check compares; it adds no type
(provisional, 12-17, register D126).

## Interactions

- `logic.match.refine` is unchanged: a `match` on a logical value still
  refines each arm. A then branch of `if decide!(p)` knows `p`'s decider is
  `true`.
- `logic.unreachable` is unchanged: `unreachable(_)` marks a path that the
  facts rule out. `ops.reachable` is about control flow, not about facts.
- `trust.import.check` is unchanged; `trust.import.types` now says how the
  check spells the C names.
- `values.match.modes` is unchanged; Chapter 31 states its consequence for
  borrowed bindings.

## Prior art

Lean's `decide` and Rust's `bool::then` keep a decision procedure separate
from a boolean choice. Rust rejects nothing as unreachable but warns
(`unreachable_code`), and `core::ffi` declares the C names as aliases.

## Unresolved questions

- Whether `T: Logical` alone should be enough for a by-value parameter of a
  pure logic fn without `Copy`.
- Whether the `const` mark on a C pointer (D126, provisional) is confirmed.
  Its grammar line (`type1`, chapter 30) and its litmus examples follow
  in a design PR once the compiler on main parses the mark.
- Which further architectures the target table should name; each needs its
  C ABI's `char` sign and `long` width.

## Known gaps

- PR #242 does not yet evaluate a rewrite's terms before matching;
  `litmus/logic-rewrite/evaluated-source.accept.prvb` is recorded as a
  Chapter 13 gap there until that build lands.

- `litmus/gen-assoc/copy-projection-used-twice.accept.prvb` stops at a
  compiler bug in PR #242 (a Copy projection is moved); it is being fixed.
- `T: Logical` passed by value in a pure logic fn still needs `Copy`
  evidence in the compiler (ledger M1-44 and M1-125). The accept example
  writes `Logical + Copy` until that is fixed.
- PR #242 does not yet accept `litmus/life-final/smaller-mut.accept.prvb`
  (`final!` of a `RefMut` in a postcondition) or
  `litmus/ops-pat/slice-ends.accept.prvb` (a slice pattern on a slice); both
  are recorded as Chapter 13 gaps there.

## Rules

| Rule | Examples |
|---|---|
| `logic.if` | `litmus/logic-decide/proposition-condition.reject.prvb`, `litmus/logic-decide/decided-condition.accept.prvb` |
| `logic.rewrite.compare` | `litmus/logic-rewrite/evaluated-source.accept.prvb`, `litmus/logic-rewrite/different-value.reject.prvb` |
| `core.check.trait` | `litmus/gen-assoc/copy-projection-used-twice.accept.prvb`, `litmus/gen-assoc/copy-item-not-copy.reject.prvb` |
| `logic.decide` | `litmus/logic-decide/decided-condition.accept.prvb` |
| `logic.fn.model` | `litmus/logic-fn-model/bare-runtime-parameter.reject.prvb`, `litmus/logic-fn-model/model-of-parameter.accept.prvb` |
| `ops.reachable` | `litmus/ops-reachable/after-return.reject.prvb`, `litmus/ops-reachable/conditional-exits.accept.prvb` |
| `logic.unreachable.logic` | Example rewritten with decide! (decision 1); `litmus/logic-unreachable/empty-arm.accept.prvb` |
| `life.final` | `litmus/life-final/smaller-mut.accept.prvb` |
| `trust.import.contract` | `litmus/trust-import/contract-assumed.accept.prvb` |
| `trust.import.types` | `litmus/trust-import/c-type-name.accept.prvb`, `litmus/trust-import/fixed-width-for-c-name.reject.prvb`; the const mark's examples land with the build PR (P0131 on a non-pointer type and outside an import block) |
| `ops.pat.modes` | `litmus/ops-pat/borrowed-binding.accept.prvb`, `litmus/ops-pat/move-out-of-borrow.reject.prvb` |
| `ops.pat.slice` | `litmus/ops-pat/slice-ends.accept.prvb`, `litmus/ops-pat/slice-unknown-index.reject.prvb` |
| `gen.trait.contract.restate` | Example contract rewritten with decide! (decision 1); `litmus/range-loops/restated-concrete.accept.prvb` |

## Alternatives

- Keep implicit deciding of comparisons in logical conditions: rejected by
  the owner, because a boolean choice and a decision procedure are different
  steps and the source should show both.
- Let `T: Copy` admit a runtime `T` in logic: rejected, because the model is
  what logic sees, and Copy says nothing about it.
- Warn on unreachable code instead of rejecting: rejected by the owner, for
  one rule in runtime, logical and proof code.

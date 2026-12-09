# RFC 0036: A proof slot on every proved operation

- **Status:** draft
- **Issue:** issues/proof-slots.md
- **Supersedes:** none

## Summary

Every built-in operation that has an obligation can be given its proof
explicitly: `a + b by h`, `n / d by nz`, `x as u8 by h`, `i += 1 by h`.
Without `by`, the obligation is a hole, found from the facts in scope, as
today. This lets a proof that the writer knows about be named at the use,
so it is never silently missed. It also states, in one table, the exact
proposition each operation owes.

This RFC adds chapter 37 (`ops.by`, `ops.by.ops`, `ops.by.prop`,
`ops.by.operands`, `ops.by.group`, `ops.by.result`, `ops.by.search`). It
builds on RFC 0003 (accepted), which makes `+`, `-`, `*`, negation, a
narrowing `as` and signed `MIN / -1` proved (`ops.no-test`). It changes
no accepted rule. `by` already exists after `prove!(..)` (`logic.prove`),
and keeps that meaning there.

On 2026-12-09 the owner set the principle this RFC follows: anything that
needs a proof should have an explicit place to put it. The owner also
decided the shape of the answer: a primitive operation takes a proof with
`by`, and otherwise searches the scope. Layers of methods and generic code
(`add<Proved>`, `add<Asserted>`, and the operator interfaces for
non-primitive types) are built on top of that.

Accepting this RFC authorizes the proposed chapter 37 and its 25 package
examples. Nothing has run. Every example is marked `unparsed` until the
parser reads `by` after an operation.

## Motivation

RFC 0003 makes `a + b` owe a proof that the sum fits. The only ways to
meet it today are implicit:

```
fn sum(a: u32, b: u32, fits: @(a + b < pow2(32))) -> u32 {
    a + b              // found: `fits` is a fact in scope
}
```

Three problems follow.

- **A proof the writer gave may not be the one that is used.** If `fits`
  is stated a little differently from what the operation owes (for
  example `a + b <= u32::MAX`), the search may still succeed through
  `linear`, or it may fail with no mention of `fits`. Nothing connects the
  proof to the operation it was written for.
- **There is nowhere to put a proof that is not a fact in scope.** The
  only workaround is `prove!(P) by e;` as a separate statement before the
  operation. That makes `P` known for the rest of the block, which is
  more than was meant.
- **Nothing says exactly what an operation owes.** `ops.split` describes
  each obligation in a phrase ("the divisor is not zero"). An explicit
  proof must match a precise proposition, so the language has to state
  it.

Calls already have a slot for this: `f(x) # (h, deed)` passes `needs`
entries explicitly (`fn.contract.explicit`). Built-in operations have no
`needs` list, so they have no slot.

## Design

The rules are in
[spec/37-proposed-proof-slots.md](../../spec/37-proposed-proof-slots.md).

**The form.** `e by p` puts the proof `p` in the slot of the operation
`e`. `p` is any proof expression, or a block whose value is a proof, or
`compute` or `linear` to name one procedure, as after `prove!`. `by _` is
a hole, the same as writing nothing. The proof is a single tight operand
(a name, a path, a call, `_`, or something in parentheses or braces), so
`a + b by h > c` gives `h` to the `+` and then compares. In the head of
an `if`, `while`, `for` or `match`, a proof block goes in parentheses,
as a struct literal does there. `prove!(P) by e` keeps its own meaning
(`logic.prove`), since `prove!` is not an operation. A proof given with `by` is checked
by the kernel like any other proof. No search runs for that operation.

```
fn sum(a: u32, b: u32, fits: @(a + b < pow2(32))) -> u32 { a + b by fits }
fn ratio(n: u32, d: u32, nz: @(d != 0)) -> u32 { n / d by nz }
fn low(x: u32, h: @(x < pow2(8))) -> u8 { x as u8 by h }
fn mid(lo: u32, hi: u32) -> u32 needs(@(lo <= hi)) { lo + (hi - lo) / 2 by linear }
```

**Which operations.** `by` is kept as small as bootstrapping needs. It is
the proof slot of the built-in operations on built-in types, which are the
primitives of the core:

- the integer operations of `ops.no-test`;
- division and remainder;
- a narrowing `as`;
- the compound assignments of those operations;
- indexing and slicing of arrays and slices, whose core form `p[o; t]`
  already has a proof slot.

Every other obligation belongs to a trait or library member and is stated
by its `needs`: indexing a `Vec` or any other type through `Index`
(`ops.index`), slicing a `str`, and an operator on a type that is not
built in. The operator form searches, and the explicit form is the method
call with `#`, as for any call (`v.index(i) # (h)`, the `Index` member of RFC 0037). `by` on such an
operation is an error, P0323, that gives the method form. The same error
covers `by` on an operation that owes nothing: a comparison, a bitwise
operator, `>>` (which never fails, RFC 0033), logical arithmetic on `Nat`
and `Int`, a call, a place or a literal. An error is better than ignoring
the proof, because an ignored proof is exactly what the owner's principle
rules out.

**What the proof must prove.** Each built-in operation owes one exact
proposition (`ops.by.prop`). For unsigned `+` it is `a + b < pow2(W)`,
which is the spelling RFC 0003 already uses in `u32::add`. For signed
operations it is the two-sided range. For signed `/` and `%` it is the
conjunction of a nonzero divisor and not `MIN / -1`. For an array or
slice index it is `i < v.len()`, and for a range `a <= b && b <= v.len()`.
`p` must have that
type up to evaluation, as an explicit `needs` entry must. A proof of
something that merely implies the obligation, such as `a + b < 100`, is
rejected (P0312, "does not prove"). The message gives the exact
proposition. Rule B4 in the decision issue considers the alternative.

**How the proposition names the operands.** A place, a literal or a
constant is named by its model. An operand that is itself a built-in
operation is named by its exact result in logic, so the outer `+` of
`a + b + c` owes `a + b + c < pow2(32)` (`ops.by.operands`). The inner
operation gives `r === a + b` (`ops.result-facts`), and elaboration uses
that fact to connect the two. Any other operand, such as a call or a
block, has no name in logic. An explicit proof term for an operation on
it is rejected (P0324), with help that says to bind the operand to a
local first. A named procedure is still allowed there.

**Grouping.** `by` binds more loosely than every operator except the
assignments, and gives its proof to the outermost operation on its left.
Inner operations are holes unless parenthesized with their own `by`:

```
a + b + c by h                 // h for the outer +; the inner + is found
(a * b by h1) + c by h2        // each its own
let s = a + b by h;            // h for the +
x += 1 by h;                   // h for the += (the one exception, below)
lo <= (i + 1 by h) < n         // inside a comparison chain, in parentheses
```

The compound assignment is the one exception to the precedence reading:
a `by` that ends it belongs to it. `i += 1 by h` is the common case, and
under the plain precedence reading `h` would go to the literal `1`, which
has no obligation.

**Meaning and erasure.** An operation given its proof gives the same
result facts as one whose proof was found. The proof does not enter the
scope (`ops.by.result`). It is logical, so it compiles to nothing. In
Core it is the proof operand of the proved primitive, which a hole fills
otherwise.

**When the search fails.** P0312 gives the exact proposition. Its help
names the three ways to meet it: `by` with a proof, a fact from `needs`
or `assert`, or the assured form `a.add<Asserted>(b)` (`ops.by.search`).

**Calls keep `#`.** A call already has a slot for every `needs` entry,
written with `#`. `a.add<Proved>(b)` is a call, so its proof is passed
with `#`. Its entries are those of RFC 0003's `u32::add`: `&()` and a
proof of `Proved::exempt() || a + b < pow2(32)`. `by` is for the
primitives, which have no `needs` list. Everything built on them (methods,
generic code over an assurance, the operator traits of std) states its
obligations in `needs`, so its explicit slot is `#`.

## Rules

| Rule | Examples |
|---|---|
| `ops.by` | `litmus-packages/proof-slots/explicit-proof.accept.json`, `litmus-packages/proof-slots/hole-without-by.accept.json`, `litmus-packages/proof-slots/by-underscore.accept.json`, `litmus-packages/proof-slots/by-procedure.accept.json`, `litmus-packages/proof-slots/proof-then-compare.accept.json`, `litmus-packages/proof-slots/wrong-proposition.reject.json` |
| `ops.by.ops` | `litmus-packages/proof-slots/array-index.accept.json`, `litmus-packages/proof-slots/slice-range.accept.json`, `litmus-packages/proof-slots/str-slice.reject.json`, `litmus-packages/proof-slots/division.accept.json`, `litmus-packages/proof-slots/narrowing-as.accept.json`, `litmus-packages/proof-slots/compound-assignment.accept.json`, `litmus-packages/proof-slots/no-obligation.reject.json`, `litmus-packages/proof-slots/comparison-no-obligation.reject.json`, `litmus-packages/proof-slots/logical-arithmetic.reject.json` |
| `ops.by.prop` | `litmus-packages/proof-slots/array-index.accept.json`, `litmus-packages/proof-slots/slice-range.accept.json`, `litmus-packages/proof-slots/explicit-proof.accept.json`, `litmus-packages/proof-slots/division.accept.json`, `litmus-packages/proof-slots/narrowing-as.accept.json`, `litmus-packages/proof-slots/wrong-proposition.reject.json`, `litmus-packages/proof-slots/signed-division.reject.json` |
| `ops.by.operands` | `litmus-packages/proof-slots/outermost-only.accept.json`, `litmus-packages/proof-slots/call-operand-local.accept.json`, `litmus-packages/proof-slots/call-operand.reject.json` |
| `ops.by.group` | `litmus-packages/proof-slots/outermost-only.accept.json`, `litmus-packages/proof-slots/inner-in-parentheses.accept.json`, `litmus-packages/proof-slots/compound-assignment.accept.json`, `litmus-packages/proof-slots/let-initializer.accept.json`, `litmus-packages/proof-slots/in-a-chain.accept.json`, `litmus-packages/proof-slots/inner-proof-misplaced.reject.json` |
| `ops.by.result` | `litmus-packages/proof-slots/result-facts.accept.json` |
| `ops.by.search` | `litmus-packages/proof-slots/hole-without-by.accept.json`, `litmus-packages/proof-slots/search-failure-help.reject.json` |

`ops.by.result` has no rejected example. The only rejection would show a
fact staying out of scope, but a proof given with `by` was already in
scope, or was built from facts that were. `in-a-chain` assumes RFC 0035
(comparison chains, proposed). Without it, the example is rewritten with
`&&`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Operator interfaces and `Index` state their obligations in `needs`; their explicit slot is the method call with `#`, not `by` |
| Contracts, logic and proofs | A new place to give a proof. Holes and `linear` are unchanged. `ops.by.prop` states the exact obligation of each built-in operation, which `ops.split` only described |
| Ownership and permissions | None: the operations that take `by` need no permission |
| Erasure and runtime behavior | None. The proof fills the proof operand of the Core proved primitive and erases |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | New P0323 (`by` where nothing is owed, or on an operation that calls a trait member, with the method form in its help) and P0324 (an explicit proof for an operation on an operand with no name in logic). P0312 gains a "does not prove" form for a given proof of the wrong proposition, and help that names `by` |
| Trust model and Lean model | No new trust. The kernel checks the given term. The Lean elaboration model, when written, maps `by p` to the same proof operand a hole fills |
| Grammar | `by` is a contextual keyword after an expression (agent 1's grammar chapter, RFC 0028). It joins `ops.precedence` as one row, plus the compound-assignment exception |

## Alternatives

- **`#` instead of `by`.** `a + b # h` reuses the call's entry syntax.
  It reads as "the needs of `+`" and is one spelling for every slot. But
  `#` after an expression in tail or `return` position already attaches
  a returned proof (`fn.contract.return`). `{ a + b # h }` would then be
  ambiguous between the two. `by` has no such clash, and it already means
  "with this proof" after `prove!`.
- **A proof that implies the obligation.** `by h` could add `h` as the
  only fact and run `linear`. That is friendlier, but then `by` no longer
  says which proof the kernel checks, and it overlaps with putting `h` in
  scope. A writer who wants it says `by linear` with `h` in scope.
- **A tuple of proofs for nested operations**, `a + b + c by (h1, h2)`.
  That form is positional over a tree the reader cannot see. Parentheses
  say the same thing at each operation.
- **Keep search only.** This is today's design. It fails the owner's
  principle.

## Prior art

- Lean: `xs[i]'h` gives an index's bound proof explicitly. `xs[i]` uses
  the tactic `get_elem_tactic`, and `xs[i]!` panics. This is the same
  three-way split as `by h`, a hole, and `Asserted`.
- F*: refinement obligations are discharged by SMT, with `assert ... by`
  for tactics.
- Dafny: obligations are discharged by SMT, with no explicit slot.

## Unresolved questions

Decided by the owner on 2026-12-09: the principle (an explicit proof slot
on every operation that needs one), `by` as the slot on primitive
operations, and search when it is absent. Then, on
[proof-slots](../../issues/proof-slots.md): B1 (`by`), B3 (grouping, with
the compound-assignment exception) and B5 (an operand that is a call is
bound to a local first). On B2 the owner asked for `by` to stay as small
as bootstrapping needs, with traits and `needs` taking over above the
primitives. The RFC now gives `by` to the core's primitives only, and B4's
table covers only those.

The owner confirmed the narrowed B2 and B4 the same day. All of B1 to B5
are decided. Operators on other types follow the same split through std's
traits (RFC 0037): the natural form defaults to `Proved` with a scope
search, and methods give the asserted form and the explicit proof.

Each blocks only the part of chapter 37 that it names. Implementation
order:

1. Parser and grammar chapter (agent 1).
2. Typed tree: a `by` proof on the `Prim` node and on array and slice
   indexing (agent 2).
3. Elaboration: the proof operand, or a hole (agent 3).
4. Diagnostics P0323 and P0324.

Each stage gets its Lean model and differential test. The kernel needs
nothing new.

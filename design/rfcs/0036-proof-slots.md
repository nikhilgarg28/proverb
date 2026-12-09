# RFC 0036: A proof slot on every primitive operation

- **Status:** accepted
- **Issue:** issues/proof-slots.md
- **Supersedes:** none

## Summary

Every primitive operation that has an obligation can be given its proof
explicitly: `a + b by h`, `n / d by nz`, `x as u8 by h`, `i += 1 by h`,
`(xs[i] by h) = v`. Without `by`, the obligation is a hole, found from the
facts in scope, as today. A proof the writer has in mind is named at the
use, so it is never silently missed, and one set of tables states the
exact proposition each primitive owes.

On 2026-12-09 the owner set the principle this RFC follows: anything that
needs a proof has an explicit place to put it. The owner decided the
shape: a primitive operation takes a proof with `by` and otherwise
searches the scope; everything above the primitives (methods, generic code
over an assurance, std's operator traits of RFC 0037) states its
obligations in `needs`, whose explicit slot is `#` on the method call.

This RFC adds chapter 37: `ops.by`, `ops.by.where`, `ops.by.target`,
`ops.by.place`, `ops.by.inner`, `ops.by.ops`, `ops.by.prop`,
`ops.by.operands`, `ops.by.result` and `ops.by.search`. It builds on RFC
0003 (accepted), which makes `+`, `-`, `*`, negation, a narrowing `as` and
signed `MIN / -1` proved (`ops.no-test`), and on RFC 0033 for `<<`. It
amends three accepted rules: `logic.prove` (`prove!(P)` becomes an
operation whose obligation is `P`, so its `by` is this one), `ops.split`
(its phrases for indexing, division and shifts are stated exactly), and
RFC 0028's `syntax.lex.contextual` (where `by` is a keyword).

Accepting this RFC authorizes chapter 37 and its 46 package examples.
Nothing has run. Examples that write `by` after an operation are marked
`unparsed` until the parser reads it; the three without it parse today.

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
`e`. `p` is a postfix expression (a name, a path, a projection such as
`h.0`, a call or method call, or something in parentheses or braces),
`_` for a hole, or `compute` or `linear` to name one procedure. A call's
`#` entries inside `p` belong to that call. The kernel checks `p`; no
search runs for that obligation.

**Where it is written.** `e by p` ends an expression: a statement, the
right side of `let`, `=` or a compound assignment, a `return` or `break`
value, a list element or argument, a tail, or the inside of parentheses.
Nothing follows `p` but `;`, `,`, `)`, `]` or `}` (`ops.by.where`). This
is a production rather than a precedence row, so that `c < a + b by h`
and `a + b by h > c` are both errors that suggest the parentheses, rather
than one meaning something else. `e by p by q` is the same error.

**What it proves.** `p` proves the outermost operation of `e`; inner
operations are holes unless parenthesized with their own `by`
(`ops.by.target`). In a compound assignment, the `by` that ends it belongs
to the assignment, so `i += 1 by h` works. The holes inside `e` may use
the proposition `p` proves (`ops.by.inner`): `a + b + c by lem(..)`
proves the inner unsigned sum from the lemma. The proof itself enters no
scope after `e`.

**Places.** Indexing is usually a place. `(xs[i] by h)` is the same place
with the index proved, so `(xs[i] by h) = v`, `&mut (xs[i] by h)` and
`(xs[i] by hi) += 1 by ha` all have an explicit form (`ops.by.place`).

**Which operations.** Only the primitives of the core take `by`
(`ops.by.ops`): integer `+ - * << / %` and negation, a narrowing `as`,
their compound assignments, indexing and the slice ranges `a..b`, `a..=b`,
`..b`, `a..` of arrays and slices, and `prove!(P)`. Everything else that
owes a proof (`Vec` and other `Index` types, `str` slicing, operators on
types that are not built in) is a library member whose `needs` states its
obligation; its explicit form is the method call with `#`, for example
`v.index(i) # (h)` (RFC 0037). `by` on such an operation, or on one that
owes nothing, is an error, P0323, whose help gives the method form.

**The exact propositions.** `ops.by.prop` gives one proposition for each
operation, over the operands' models (`Nat` for unsigned, `Int` for
signed). `p` must have that type up to evaluation, as an explicit `needs`
entry must. Evaluation unfolds `pow2` of a numeral and `T::MIN` and
`T::MAX` of fixed-width types, not `usize::BITS`, so acceptance never
depends on the target. A narrowing `as` owes only the clauses that can
fail for its sign combination. A proof of something that merely implies
the obligation is rejected, and the message gives the exact proposition;
a writer who wants `linear` to bridge the gap writes `by linear`.

**How the proposition names operands.** A place, literal or constant is
named by its model; `v.len()` of an array or slice is its length; an
inner built-in operation is named by its exact result, which its result
fact connects (`ops.by.operands`). A call, a `Deref` dereference or a
block has no name in logic, and an explicit proof term on it is P0324,
with help to bind it to a local first.

**Meaning and erasure.** The proof is logical and compiles to nothing; in
Core it is the primitive's proof operand, which a hole fills otherwise.
The operation gives its usual result facts (`ops.by.result`).

**When the search fails.** P0312 gives the proposition, and its help
names `by`, a fact from `needs` or `assert`, and, for the operations of
`ops.no-test`, `a.add<Asserted>(b)` (`ops.by.search`). No message uses
the words of the compiler's internals.

## Rules

| Rule | Examples |
|---|---|
| `ops.by` | `litmus-packages/proof-slots/by-procedure.accept.json`, `litmus-packages/proof-slots/by-underscore.accept.json`, `litmus-packages/proof-slots/explicit-proof.accept.json`, `litmus-packages/proof-slots/hole-without-by.accept.json`, `litmus-packages/proof-slots/operand-projection.accept.json`, `litmus-packages/proof-slots/wrong-proposition.reject.json` |
| `ops.by.where` | `litmus-packages/proof-slots/block-proof-in-if-head.reject.json`, `litmus-packages/proof-slots/by-twice.reject.json`, `litmus-packages/proof-slots/in-a-chain-unparenthesized.reject.json`, `litmus-packages/proof-slots/proof-in-parentheses-compared.accept.json`, `litmus-packages/proof-slots/proof-then-compare.reject.json` |
| `ops.by.target` | `litmus-packages/proof-slots/compound-assignment.accept.json`, `litmus-packages/proof-slots/compound-inner-proof.reject.json`, `litmus-packages/proof-slots/in-a-chain.accept.json`, `litmus-packages/proof-slots/inner-in-parentheses.accept.json`, `litmus-packages/proof-slots/inner-proof-misplaced.reject.json`, `litmus-packages/proof-slots/let-initializer.accept.json`, `litmus-packages/proof-slots/outermost-only.accept.json`, `litmus-packages/proof-slots/place-compound.accept.json` |
| `ops.by.place` | `litmus-packages/proof-slots/place-assign.accept.json`, `litmus-packages/proof-slots/place-compound.accept.json`, `litmus-packages/proof-slots/place-field-not-index.reject.json` |
| `ops.by.inner` | `litmus-packages/proof-slots/inner-from-lemma.accept.json`, `litmus-packages/proof-slots/signed-inner-not-implied.reject.json` |
| `ops.by.ops` | `litmus-packages/proof-slots/array-index.accept.json`, `litmus-packages/proof-slots/comparison-no-obligation.reject.json`, `litmus-packages/proof-slots/compound-assignment.accept.json`, `litmus-packages/proof-slots/division.accept.json`, `litmus-packages/proof-slots/full-range-no-obligation.reject.json`, `litmus-packages/proof-slots/inclusive-range.accept.json`, `litmus-packages/proof-slots/logical-arithmetic.reject.json`, `litmus-packages/proof-slots/narrowing-as.accept.json`, `litmus-packages/proof-slots/no-obligation.reject.json`, `litmus-packages/proof-slots/open-ranges.accept.json`, `litmus-packages/proof-slots/place-field-not-index.reject.json`, `litmus-packages/proof-slots/prove-by-unchanged.accept.json`, `litmus-packages/proof-slots/slice-range.accept.json`, `litmus-packages/proof-slots/str-slice.reject.json` |
| `ops.by.prop` | `litmus-packages/proof-slots/array-index.accept.json`, `litmus-packages/proof-slots/division.accept.json`, `litmus-packages/proof-slots/explicit-proof.accept.json`, `litmus-packages/proof-slots/generic-length.accept.json`, `litmus-packages/proof-slots/inclusive-range.accept.json`, `litmus-packages/proof-slots/narrowing-as.accept.json`, `litmus-packages/proof-slots/open-ranges.accept.json`, `litmus-packages/proof-slots/signed-division.reject.json`, `litmus-packages/proof-slots/signed-to-unsigned-as.accept.json`, `litmus-packages/proof-slots/slice-range.accept.json`, `litmus-packages/proof-slots/unsigned-to-signed-as.accept.json`, `litmus-packages/proof-slots/usize-numeral-width.reject.json`, `litmus-packages/proof-slots/usize-width.accept.json`, `litmus-packages/proof-slots/wrong-proposition.reject.json` |
| `ops.by.operands` | `litmus-packages/proof-slots/call-operand-local.accept.json`, `litmus-packages/proof-slots/call-operand.reject.json`, `litmus-packages/proof-slots/len-minus-one.accept.json`, `litmus-packages/proof-slots/outermost-only.accept.json` |
| `ops.by.result` | `litmus-packages/proof-slots/result-facts.accept.json` |
| `ops.by.search` | `litmus-packages/proof-slots/hole-without-by.accept.json`, `litmus-packages/proof-slots/search-failure-help.reject.json` |

`ops.by.result` has no rejected example: a rejection would show a fact
staying out of scope, but the proof given was already in scope or built
from facts that were. Operators on types that are not built in, and
`Vec` indexing, get their P0323 examples with RFC 0037, which declares
those traits.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Operator traits and `Index` state their obligations in `needs` (RFC 0037); their explicit slot is `#` on the method call |
| Contracts, logic and proofs | A new place to give a proof. `prove!(P)` becomes an operation whose obligation is `P`. Holes and `linear` are unchanged, except that the holes inside `e` may use what `p` proves. `ops.by.prop` states each primitive's exact obligation |
| Ownership and permissions | None: the operations that take `by` need no permission. `(e by p)` is a place exactly when `e` is |
| Erasure and runtime behavior | None. The proof fills the proof operand of the core's primitive and erases |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | New P0021 (`by` where an expression does not end, or a second `by`), P0323 (`by` where nothing is owed, or on a library member, with the method form) and P0324 (an explicit proof on an operand with no name in logic). P0312 gains "does not prove" with the exact proposition, and per-operation help |
| Trust model and Lean model | No new trust. The kernel checks the given term. The Lean elaboration model maps `by p` to the proof operand a hole fills |
| Grammar | `by` becomes a keyword after an expression in the positions of `ops.by.where` (amends `syntax.lex.contextual`). It is not a row of `ops.precedence` |
| Comparison chains (RFC 0035) | A proved operation in a chain is parenthesized: `lo <= (i + 1 by h) < n` |

## Alternatives

- **`#` instead of `by`.** `a + b # h` reuses the call's entry syntax, but
  `#` after an expression in tail or `return` position already attaches a
  returned proof (`fn.contract.return`), so `{ a + b # h }` would be
  ambiguous. `by` already means "with this proof" after `prove!`.
- **`by` as a precedence row.** A binding power for `by` makes
  `c < a + b by h` give `h` to the comparison and lets
  `a + b by h1 + c by h2` chain without parentheses. The production of
  `ops.by.where` makes every such case an error with one fix.
- **A proof that implies the obligation.** `by h` could add `h` and run
  `linear`. Then `by` would no longer say which proof the kernel checks.
  `by linear` with `h` in scope says it when wanted.
- **A tuple of proofs for nested operations**, `a + b + c by (h1, h2)`.
  Positional over a tree the reader cannot see; parentheses say the same
  at each operation.
- **`by` on every operation that owes a proof, library ones included.**
  The owner chose to keep `by` to the primitives (B2); above them `needs`
  and `#` are the one mechanism.
- **Keep search only.** Today's design; it fails the owner's principle.

## Prior art

- Lean: `xs[i]'h` gives an index's bound proof explicitly. `xs[i]` uses
  the tactic `get_elem_tactic`, and `xs[i]!` panics. This is the same
  three-way split as `by h`, a hole, and `Asserted`.
- F*: refinement obligations are discharged by SMT, with `assert ... by`
  for tactics.
- Dafny: obligations are discharged by SMT, with no explicit slot.

## Unresolved questions

None. The owner decided on 2026-12-09: the principle, `by` as the slot of
the primitives with search when absent, and B1 to B5 on
[proof-slots](../../issues/proof-slots.md). The independent review of the
same day (`/mnt/project-files/rfc-0036/review-2026-12-09.md`, summarized in
the issue's log) is addressed here; its points refine B3 and B4 without
reopening them: the production of `ops.by.where` in place of a precedence
row, places, the holes inside `e`, the exact propositions and ranges, and
the amended rules.

Implementation order, each stage with its Lean model and differential
test:

1. Parser and grammar chapter (agent 1): `by` in the positions of
   `ops.by.where`, P0021.
2. Typed tree (agent 2): a `proof: Option<Expr>` on the `Prim` node, on
   array and slice indexing and on `prove!`; P0323 and P0324.
3. Elaboration (agent 3): the proof operand of the core's primitive, or a
   hole that may use `p`'s proposition for the operations inside `e`.
4. Core (agent 3): the obligation of a proved primitive computed by the
   core from the operation and its operand types, so the kernel checks
   exactly the proposition of `ops.by.prop`.

The kernel needs nothing new.

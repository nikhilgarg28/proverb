# Proof slots on proved operations

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0036; `by` after an operation in the parser, typed tree, elaboration and their Lean models
- **Rules:** `ops.by`, `ops.by.ops`, `ops.by.prop`, `ops.by.operands`, `ops.by.group`, `ops.by.result`, `ops.by.search`

## Scope

RFC 0003 makes `+`, `-`, `*`, negation and a narrowing `as` proved. Their
obligation, like that of division and indexing, can only be met from facts
in scope. [RFC 0036](../design/rfcs/0036-proof-slots.md) gives each
operation with an obligation an explicit proof slot, `e by p`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| B1 | The spelling of the slot | (a) `a + b by h`; (b) `a + b # h`, the call's entry syntax, which clashes with a returned proof attached by `#` in tail and `return` position | (a) |
| B2 | Which operations take it | (a) the core's primitives only: integer operations, division and remainder, narrowing `as`, their compound assignments, and indexing and slicing of arrays and slices; everything else states its obligation in `needs` and takes `#` on the method form; (b) also operators that call an interface member | (a), decided |
| B3 | Grouping | (a) `by` binds looser than every operator but the assignments and proves the outermost operation on its left; a `by` ending a compound assignment belongs to it (`i += 1 by h`); (b) the same with no exception, so `(i += 1) by h` | (a) |
| B4 | What the proof must prove | (a) exactly the primitive's proposition (the tables in `ops.by.prop`), up to evaluation, as an explicit `needs` entry; (b) anything from which `linear` reaches it | (a) |
| B5 | An operand with no name in logic, such as a call | (a) an explicit proof term is rejected (P0324) with help to bind it to a local; a named procedure is allowed; (b) name the call's result through its `gives` | (a) |

## Log

### 2026-12-09

The owner set the principle: anything that requires a proof has an
explicit slot to put it in, or a writer may think a proof is in scope when
it is not being found. Primitive operations take a proof with `by`, and
otherwise search the scope. Methods and generics (`add<Proved>`,
`add<Asserted>`, std operator interfaces for non-primitive types) are
layered on top. B1 to B5 are the edge cases RFC 0036 raises.

### 2026-12-09, review

The review agent was not available in this session, so the author
reviewed the draft against the playbook. It found two problems. First,
how far the proof after `by` extends: the proof is now one tight operand,
so `a + b by h > c` compares the result, and a proof block in an
`if`/`while`/`for`/`match` head goes in parentheses. Second, `prove!(P)
by e` needed separating from the new form. Both are fixed in RFC 0036.
The P0323 and P0324 codes are unused on every branch.

### 2026-12-09, owner

B1 (`by`), B3 (grouping, with the compound-assignment exception) and B5
(bind a call operand to a local first) decided as recommended. On B2 the
owner asked to keep `by` as small as bootstrapping needs, with traits and
`needs` taking over above the primitives. B2 and B4 are narrowed to the
core's primitives: integer operations, narrowing `as`, and array and slice
indexing. `Vec` and other indexing, `str` slicing and operator traits take
`#` on the method form. Awaiting the owner's confirmation of the narrowed
B2 and B4.

### 2026-12-09, owner confirms B2 and B4

The owner confirmed the narrowed B2 and B4 (08:26Z). Primitives take
`by`. Every other operation goes through a std trait: the natural form
defaults to `Proved` and takes its proof from the scope, and methods give
the asserted form and the explicit proof (RFC 0037). All of B1 to B5 are
decided.

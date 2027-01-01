# Log of the Lean model

What writing the specification as Lean definitions forced to be made
sharper, what was found, and where the model departs from the text. Entries
are in the order they came up. Nothing here has been applied to the
specification; each entry of the first section is an issue in `issues/`.

## Gaps and questions for the specification

**1. No rule builds a struct that holds a permission.** A struct literal
takes operands, and a permission place is never an operand
(`core.check.put`). So `Box { p, own }` cannot be written in the core. The
model treats a moved-out struct local as open with every field moved-out,
which generalizes one sentence of `core.check.drop-def`. A value is then
built by assigning its runtime fields, `put`ting its permissions, and
`pack`. The specification should say this, or give the literal a
permission part.

**2. `put` into a field checks a type that is not yet fixed.**
`core.check.put` requires the permission's type to equal the place's type.
For a field, that type mentions sibling fields, which may be unset or may
change before `pack`, and `pack` checks the equality again. The model
checks a field only at `pack`, and a local of permission type at `put`.
The rule should say which is meant.

**3. The invariant on deeds needs a base case.** `perm.invariant` says the
join of all deeds at an asset is valid. With no deeds the join is
`empty`, and `valid(empty)` is not one of the laws of `Charter`. The model
states the invariant over assets that have at least one deed. The
alternative is a fifth law. (It follows from the other four whenever any
valid value exists.)

**4. Soundness says nothing about a linear type that holds no permission.**
`core.sound.statement` speaks of stuck states and of the ledger. A
`!Discard` struct with no permission in it (a ticket, a protocol state)
appears in neither: duplicating or dropping one reaches no stuck state and
changes no deed. The checker does reject both. Of the randomly generated
programs that the checker rejected, only about a quarter reach a stuck state when run
anyway; most of the rest are leaks and reuses of such values. Either the theorem
gains a clause for them (each linear value is consumed exactly once along
every path that returns), or the text says their linearity is a checked
discipline outside the theorem.

**5. Whether a plain local may differ across a join.** `core.check.join`
and `values.open.join` require the states of all places to agree. The model
applies this to plain locals too: one branch leaving a `u32` moved-out and
the other leaving it whole is rejected. The text does not say whether plain
places are exempt. They could be, since a moved-out plain place can be
ended either way.

**6. `&mut` of a field of a whole struct.** `core.check.call` needs the
place passed by `&mut` to be whole and afterwards gives it a fresh content.
For `&mut v.len` with `v` whole, the content of `v` cannot be updated
without opening it. The model requires `unpack` first for `&mut` of a
field, and allows `&` of a field of a whole struct. The rule should say so.

**7. Values written by `init` must not contain an empty cell.** The proof
that `init` gives `PointsTo` needs it. It holds because an operand is read
from a whole place, but the specification has no stated invariant that a
whole place has no empty cell. It will be needed as a lemma.

**8. Use after move is not undefined behaviour by itself.** By
`core.dyn.steps`, `move` reads cells and changes nothing, so the
interpreter happily reads a moved-out local. That is as specified; the
harm comes later (a second free). It means the dynamic semantics cannot be
used alone to test the move rules, which is why the random tests plant
frees and reads through pointers.

**9. An open struct with plain fields left in it.** `core.check.end` and
`core.check.return` need a local to be moved-out or of plain type, and
`core.check.drop-def` adds that an open place with every field moved-out is
moved-out. A function that takes a struct apart, moves out the fields that
matter and leaves a `u32` field in place is then rejected: the struct's
type is not plain and one field is still whole. The model accepts an open
place whose every field is moved-out or of plain type. The specification
should say this.

**10. Where the value in a cell is recorded.** For a caller to learn what
`read` returns, the permission has to say what the cell holds. The model
writes it as a second index, `PointsTo(p, v)`, and `read` has a logical
parameter `v` found by matching the permission passed. The specification
has it as state of the permission (`.value`). Both work; the index form
needed no notion of permission state in the checker.

**11. The core chapter has no rules for `using`.** Chapter 6 defines it,
and chapter 13 was not extended. The model adds two statements: `lend`,
which makes a fresh lifetime, binds a reference to a local, puts the deed
`Alive(k)` in `L`, and marks the local as lent; and `unlend`, which
consumes the deed and releases the local. A lent local can be read if lent
shared and cannot be moved, assigned, borrowed by `&mut`, opened or ended.
The surface `using` is `lend` at the start of its block and `unlend` before
each exit. Chapter 13 needs these as rules, and a content form for "lent
for a lifetime" beside the existing `lent(M)` of parameters.

**12. A lifetime's key must be new at every entry.** `ops.using.key` says
the key is local to the block. It must also differ from every key made
before, including by an earlier pass through the same statement in a loop.
Otherwise a reference from an ended lifetime could be read with the deed
of a later one that happens to have the same key. The model takes the key
from its counter of fresh names. The rule should say "fresh".

**13. A key has no name in the surface language but needs one in the
core.** In the surface, `ops.using.key` leaves the key unnamed. In the core
every logical value is an explicit variable, so `var r2: Ref<k, T>` can be
written there. The model generates keys and so cannot write that type; a
local declared with type `_` takes the type of its first value instead.
The core chapter should say that `lend` binds the key as a logical
variable, which is what makes such a declaration possible. Functions
generic in a lifetime are modelled: the lifetime parameter is bound by
matching the type of a reference passed.

**14. The core revision (design/core-contents.md).** Entries 6 and 11 to
13 are settled by that record, and the model follows it. There is no
lending statement, no reference type and no read or write through a
reference: the lifetime library is a set of trusted declarations
(`lend`, the scopes' `enter` and `exit`, `Ref.deref`, `RefMut.deref`),
declared in this monomorphic model once per type lent. `using` is an
accessor hold of the lent place, a second hold by `&` where the accessor
yields a `&mut` place, `enter`, and at the end `exit` and the releases. A
key is a logical result of `enter`, a fresh variable at every call; the
model never relies on two keys being different, only on not identifying
them. `assert` is a function with a checked body, a branch on a `bool` is
`case`, and a proposition proved by the search is a `let`. `&mut` of a
field of a whole struct updates the struct's term with `set.f`, unless a
sibling field's type mentions the field.

**15. Two rejected programs had a second reason.** Weakening a rule found
two: "a release before the scope's exit" and "a scope's enter called as a
function" each also called `exit` on a place whose scope had not been
entered properly, so they stayed rejected with the rule removed. Both now
consume the deed with a trusted function instead.

**16. Accepted core-semantics reconciliation.** The fifth charter law is
`valid_empty`; the ledger invariant now includes empty assets. An
explicit enclosing !Discard obligation survives opening and field writes;
`destruct` consumes it and leaves each field's obligation. Owned, unheld
plain locals may lose availability at joins. Typed integer constants carry
width and signedness and are range checked independently of source checks.

Permission types now retain stable indices: the one-cell example uses
`PointsTo(p)`, with the stored value in `.value`. Permission snapshots are
versioned on calls, mutable borrows, joins and loop heads. Take/put and
pack/unpack preserve those snapshots. `StructDecl.invariants` is this
fragment's representation of erased proof-field propositions; packing
requires their proofs. `Box` retains the same relation between `val` and
`own.value` without making the stored value an index of PointsTo.
Accessor holds also retain borrowed permissions, so exit cannot consume a
deed while a dereference accessor still borrows it.

`Identity.lean` separates logical cells from addresses and proves that
zero-stride slots can share an address while having distinct identities.
`WorldStep` strengthens the existing ledger projection with an issued-origin
history; its theorems preserve validity and exclude reusing an origin after
its deeds are gone. These are ghost definitions, not runtime counters.
They do not constitute a refinement proof for the complete core checker or
for every retyping, lending and allocator primitive.

## Limits of the model

These are restrictions of the first fragment, not findings.

- Monomorphic: no type or const parameters. A struct type may carry logical
  indices (`Ref<k, u32>`), and a function's logical parameters are found by
  matching the indices of what is passed.
- A place is a local, one field of a local, an element or range of an array
  local, a slice parameter, a held name or a static, or a static. There are
  no fields of fields or of elements, and no payload places. So the
  level-by-level dependency check of `core.check.call.part` is only
  exercised at one level here.
- Accessors are trusted declarations only: an accessor with a body, and
  `core.check.accessor.pass`, are not modelled.
- A `static mut` is only rejected as a place: its address and its
  `acquire` and `release` are not modelled.
- Interfaces are not modelled, so `core.check.interface` is not either.
- Propositions are terms built from `eq`, `lt`, `ne`, `not` and arithmetic.
  A function has preconditions and postconditions, a branch adds its
  condition or the negation, a call adds its `gives` facts, division needs
  its divisor proved non-zero, element and range places need their bounds,
  and `let` states a proposition. An array literal's term lists its
  elements, and the search evaluates an element, a field or a length of a
  term built by an update or a literal. Facts
  that hold in only one branch are dropped where branches meet.
- There are no proof terms and no kernel. A small proof search stands in
  for holes: rewrite with known equalities, evaluate closed arithmetic,
  look the result up among known facts, conclude `t != 0` from a known
  `k < t` and `a <= b` from a known `a < b`. It is not a model of the logic
  of chapter 5. The `apart` proofs of a call are found the same way.
- A callee's logical parameters are found by matching the permissions
  passed. The core writes them explicitly.
- `case` is by value only. There are no unions and no closures.
- Control flow is structured (`case`, `loop`) with joins implied at
  the merge, over all places and holds. The core's explicit `join` and `jump` with
  listed places and logical parameters are not modelled. A loop is checked
  in two passes: the first finds the locals its body changes, the second
  checks the body knowing nothing about them. A permission whose index
  mentions such a local cannot be carried round the loop, which is what
  logical loop parameters are for.
- `pack` names the packed value afresh, so afterwards the fields of the
  struct are not known to be what was packed. The specification's rule
  keeps them.
- There is no `drop`. Every struct or enum not declared plain behaves as
  linear.
- A local holds a structured value, not a block of flat cells. Layout,
  pointers into the middle of a block and `end` freeing a block that
  something still points into are therefore not represented.
- Memory is one-cell blocks with five primitives: `alloc`, `init`, `read`,
  `take`, `free`. No ranges, fractions or `Raw`.
- The lifetime library is modelled as the trusted declarations entry 14
  lists. The interpreter runs them by name. Freeze, Project and Split are
  not declared.
- `usize` is the model's one integer type, `u32`.
- Models and text are not modelled.

## What is checked by Lean

Everything below is accepted by Lean's kernel with no `sorry` and no
`partial` definition except a printing function.

| File | Content |
|---|---|
| `Syntax.lean` | Types, terms, places, operands, statements, declarations |
| `Check.lean` | The checker as a total function: `move`, `copy`, assignment, `take`, `put`, `unpack`, `pack`, calls with `&` and `&mut` and permission arguments, `&mut` of a part of a whole place, steps, `case` on enums and on `bool`, loops, `return`, `end`, holds of paths and of accessor calls, `release`, `enter` and the pinned deed, element and range places, `len`, function pointers, statics |
| `Dyn.lean` | The interpreter as a total function with a step budget; stuck states reported with a reason |
| `Ledger.lean` | For every `Charter`: Create, Split, Join and Update preserve the deed invariant; Validate and Validate-two follow from it; so does any sequence of rules |
| `AuthSet.lean` | The arena's authoritative-set charter satisfies every law of `Charter`, including associativity; the updates for inserting and removing a key are frame-preserving; a fragment beside the full set proves its key is live |
| `MemSound.lean` | Soundness for a small language of its own: a straight-line program of memory operations that a permission checker accepts is never stuck when run by the interpreter's primitives, and with no permission left at the end nothing is leaked |
| `Memory.lean` | Each memory primitive of the interpreter, called with the permission its contract needs, is not stuck, and leaves the heap in agreement with the permissions its contract gives |
| `Litmus.lean` | 158 programs in the core with required verdicts; each accepted one is run |
| `Fuzz.lean` | 20,000 random programs with planted mistakes (use after move, use after free, double free, a permission for the wrong pointer, a stale permission packed into a struct, branches that disagree, leaks), using branches, loops and structs that hold permissions, plus division by numbers the checker knows nothing about, guarded by a test, by an assert, by the wrong test or by nothing, lifetimes with reads through references in and out of them, numbers held by `&mut` and used directly, and elements read at unchecked indices or passed twice: 14,444 accepted, none of which reaches a stuck state; 889 of them hold a place, 893 enter a scope and 471 use an element place |

## Whether the tests can fail

Three rules of the checker were weakened one at a time, to see whether the
tests notice an unsound checker.

| Rule removed | Litmus programs failing | Accepted random programs that get stuck |
|---|---|---|
| A permission argument must have the type the callee needs | 0 | 109 |
| Branches must leave places and permissions in the same state | 1 | 257 |
| A permission passed by value leaves the caller | 2 | 0: every program is then rejected at `return` for holding a linear permission |
| Division needs its divisor proved non-zero | 1 | 287 |
| Where branches meet, only facts from both survive | 0 at first, 1 after a program was added | 37 |
| A precondition is checked at the call | 1 | 0 |
| A postcondition is checked at `return` | 1 | 0 |
| A lent local may not go out of scope | 0 at first, 1 after the program was corrected | 2 |
| Reading through a reference needs its lifetime's deed | 2 | 0 |
| A loop is checked knowing nothing of the locals it changes | 0 at first, 1 after a program was added | 0: no random program states a fact about a loop's variable |
| Nothing overlapping a held place is used against the hold | 6 | 1 |
| An element place needs its bound | 3 | 19 |
| The pinned deed is passed by value only to its scope's `exit` | 2 | 0 |
| `release` needs the deed to have been passed to `exit` | 0 at first, 1 after the program was corrected | 0 |
| Two `&mut` arguments are apart | 3 | 0 |
| A field a sibling's type mentions is not passed by `&mut` while whole | 1 | 0 |
| A function implementing `Scope::enter` is called only by `enter` | 0 at first, 1 after the program was corrected | 0 |

The first row was 0 and 0 before a wrong-pointer mistake was added to the
random programs, so the litmus set has a hole there: its one program for
that rule was also rejected for a leak. A program rejected for exactly that
reason has been added, and the first row is now 1 and 109. A litmus program
should be rejected for one reason only; the corpus in `litmus/` has not
been audited for this.

The row for loops was found from the other side: the rule was weakened in
the compiler's rewritten checker, and neither the litmus programs nor the
random ones noticed. The same weakening of the model went unnoticed too,
until the program "a loop keeps a fact about a local it changes" was added.

The model's loop rule also had a defect that no test could have found,
because no program had a `continue` to an outer loop from inside an inner
one: such a `continue` was discarded, and a program consuming a linear
value on every pass that way was accepted. It was found by reading the rule
and is corrected; two litmus programs now cover it
([issues/core-continue-to-an-outer-loop.md](../issues/core-continue-to-an-outer-loop.md)).

The tests also caught a mistake in the model itself. The first version of
the proof search passed its arguments to the rewriting function in the
wrong order, which made it accept false claims. One litmus program failed
and four random programs divided by zero after being accepted.

## What is not proved

- Soundness of the checker in `Check.lean`. `Fuzz.lean` tests the first
  clause. `MemSound.lean` proves it for a much smaller language with its
  own checker, to show the shape of the argument: an invariant relating the
  checker's state to the machine's, preserved by every accepted step, that
  rules out stuck states. The same argument for `Check.lean` needs that
  invariant extended to locals, frames, structs and references.
- That the checker in `Check.lean` implements the rules of chapter 13. The
  chapter gives rules for selected forms in prose; the model is one reading
  of them.
- Anything about lifetimes: the eleven rules remain assumptions, including
  that each `enter` gives a new lifetime. The model declares some of them,
  runs them by name and tests them; it does not derive them.
- Erasure, and contracts holding on return.

## How to run

```
cd lean
lake build && python3 run-tests.py
```

The old core's litmus runner and random programs (`Main.lean`, `Fuzz.lean`)
were deleted with the pre-chapter-13 Core (M1-222); the entries below are
its history.

Lean 4.36.0, with no dependencies.

## M1 runtime comparison, 2026-11-30

Primitive checking now rejects unknown operations, wrong operand types,
and runtime literals outside `u32`, and gives `ne` a boolean result. The
original model accepted boolean addition and an unknown primitive and then
got stuck. The issue and reproducer are in
`issues/core-primitive-signatures.md`.

The new primitive and lowering cases cover the integer boundaries,
overflow, branches introducing locals, reused names, loop exits, nested
references, struct construction, field borrows and empty payloads. Fuzzing
now varies primitive names, operand types and boundary literals as well
as the existing memory and lifetime programs. On 20,000 seeds, 14,542 are
accepted and 5,458 rejected; no accepted program gets stuck.

The exporter includes interpreter outcomes for random programs. The M1
backend runs accepted litmus programs as C11 at `-O0` and `-O2` with address
and undefined-behavior sanitizers, and `cargo xtask diff-run` compares
generated programs too. This tests erasure and C generation; it is not a
proof of either. Removing primitive validation or the literal bound from
Lean is caught by the litmus suite. Removing logical field erasure, overflow
checks or unit-returning effects in the compiler is caught by its tests.

## Conservative foreign boundaries, 2026-11-30

The accepted design in PR #24 adds explicit function and type qualification.
The model validates every defined extern signature and marked type before
erasure, including private/unused declarations and resolved published
aliases. Runtime fields of qualifying structs are inspected recursively;
logical requirements cannot be lost before the entry decision. Defined
externs may retain checked pure postconditions and reason logically inside
the body. The conservative core-v0 value set is u32, bool and nonempty,
explicitly extern Copy/Discard structs, with unit only as a void result.
Enums and other unadmitted values are rejected at this boundary.

There are 96 litmus programs. On 20,000 random seeds, 13,856 are accepted
and 6,144 rejected, with no accepted program stuck. Both Rust checkers agree
on every verdict. A 200-program native comparison compiles 138 accepted
programs with sanitizers and finds no disagreement. These are tests, not a
soundness proof. Mutations removing function admission, nominal type opt-in,
or recursive logical-field checks are caught by the Lean suite. Rust tests
also catch disabled core/source entry checks, exported internal C functions,
and a test harness that silently erases the entry's preconditions.

## Frontend boundary integration, 2026-12-01

The Lean frontend reference now checks the same extern admission rules as
the Rust source checker, including marked types outside function bodies.
The owner explicitly authorized the same author to update both for this
change; the exception is recorded in `issues/m1-erasure-and-c-choices.md`.
Elaboration preserves the approved linkage and published alias targets.
An explicit source guard also exposed a missing proof-search implication:
`not(eq(x, y))` now discharges `ne(x, y)` in the model and both Rust
checkers. The guard itself remains programmer-written.

Final integration against main at `ad7f674` passes 99 litmus programs and
20,000 random programs: 13,920 accepted, 6,080 rejected, no accepted program
stuck, and no disagreement with either Rust core checker. Native comparison
compiles 140 of 200 random programs with sanitizers, with no disagreement.
All 45 accepted core fixtures also match at both `-O0` and `-O2`.

Frontend comparison finds no disagreement: resolution compares 287 of 288
programs (the existing C-header import exclusion remains); typing compares
all 288 programs, with its existing unsupported function-form exclusions.
Eleven boundary and integration mutations are caught, including disabling
either frontend's admission, dropping linkage during elaboration, and
removing the negated-equality deduction. Mutated sources were restored and
the full workspace, model, frontend comparisons and performance gate rerun.
These checks provide regression evidence, not a proof of erasure soundness.

## Publication review corrections, 2026-12-01

The core checker now validates only foreign function entry obligations;
publication names, alias targets and unused extern type requests are checked
by the backend. Five publication programs moved from the core litmus corpus
to backend fixtures. Both Rust core checkers accept them; C implementation
and header generation reject them. Entry tests for nested permission fields,
linear values and empty aggregates still reject before erasure.

The revised model passes 94 litmus programs and 20,000 random programs:
14,037 accepted, 5,963 rejected, no accepted stuck program. Both Rust core
checkers agree with every verdict. Native comparison compiles 140 of 200
random programs with sanitizers, with no disagreement. Frontend comparison
finds no disagreements across 291 resolution programs and 292 typing
programs, with the existing reference exclusions unchanged.

Eleven review-specific mutations were caught: admitting removed logical
fields, alias targets, duplicate names or unused non-Copy/Discard types in
the backend; dropping either source type restriction; treating proof fields
as non-Copy; permitting contract elisions in Rust or Lean; publishing private
symbols; and publishing private header types. The corrected linear and
logical-field source examples become accepted when only their respective
restriction is weakened. Sources were restored after each mutation.

## Implementation boundary after reconciliation

The new core syntax and checks are shared by the Lean export and Rust
comparison. Rust uses its readable checker for the revised fragment and
keeps the interned checker for its original fragment; both dispatch over
function workers. Erasure/C covers the
executable fixtures, including array/slice views, the monomorphic trusted
lifetime library, function pointers, fixed-width constants and zero-sized
payloads. This does not extend source elaboration to every core construct.

Still outside this fragment: proof terms and the independent Rust kernel,
generic source permissions/charters, nested dependent places, accessor
bodies and passing a hold out of an accessor, fractional/region retyping,
and a whole-core ownership/refinement theorem. Existing small memory
soundness theorems and the new ghost identity lemmas must not be described
as that theorem. Source ownership/proof errors not yet diagnosed in the
front end still appear as P0301; this remains a compiler limitation.

## The procedure `linear`, 2026-12-02

The search gains `linear` (logic.hole.linear) as its last step: `Lin.linear`
in `Syntax.lean`, tried on a goal nothing earlier proves, with the facts and
the goal already rewritten and evaluated. The compiler's
`proverb_core::linear` is the same procedure step for step.

What it does. The facts and the goal's negation are turned into forms
`c + Σ k·atom` that are zero, at most zero, or other than zero. A literal is
a constant, a sum a sum, a product linear when a side is a constant, and
every other subterm an atom; the same term is the same atom. The goal is
proved when the system has no solution in the integers: equalities with a
coefficient of 1 or -1 are solved and substituted, the rest become two
inequalities, and atoms are eliminated one at a time, each row divided by
the common divisor of its coefficients with its constant rounded up. A fact
and its negation that are not arithmetic prove anything.

Four things are narrower than the rule's text, and are the questions of
`issues/linear-procedure-scope.md`:

- **Terms of the core have no types here**, so no atom is taken to be at
  least zero. `a <= a + b` is not proved.
- **A difference is not taken to be exact.** `sub a b` is an atom `s` with a
  case distinction: `b <= a` and `s = a - b`, or `a < b` and `s <= 0`. That
  is true whether the difference stops at zero or goes below it.
- **A case distinction is used only when one side of it is ruled out**; then
  the other is assumed, and this is repeated. There is no search over
  combinations of sides, so a goal that needs two distinctions open at once
  is not proved.
- **There are limits**, the same in the model and the compiler: no constant
  or coefficient above 2^62 in size, at most 256 inequalities before and
  after an atom is eliminated, at most 16 case distinctions. Past one, the
  goal is not proved. A limit can make a goal that was proved unproved when
  a fact is added.

Nothing that was decided changes: the 190 litmus programs keep their
verdicts and the 20,000 random programs split as before, 14,164 accepted
and 5,836 rejected, with no accepted program stuck. 24 litmus programs are
added for the rule, 16 accepted and 8 rejected.

The compiler is compared on the 214 exported programs, on the random
programs, and on random questions put to the search alone
(`export search`, read by `cargo xtask diff-core`): 200,000 questions,
20,110 proved, 19,856 of them by `linear` alone, no disagreement. A first
run of that comparison found three, none in `linear`: the compiler holds a
natural in 64 bits and the model's are unbounded, so a literal product past
2^64 is evaluated by one and not the other
(`issues/core-naturals-are-64-bits.md`). The questions now keep clear of
that.

Whether the tests can fail. In the compiler: reading a strict bound as a
weak one, rounding the constant down, dropping the case distinction of a
difference, and moving the limit on distinctions in the compiler alone are
each caught by a litmus program or a test of the limit; taking a difference
to be exact below zero is caught by the test that tries what `linear`
proves at every small assignment, on the naturals and on the integers.


## Accepted type/numeric foundations, 2026-12-02

The existing unbounded Nat model is now serialized using a decimal BigNat
form above u64. Its Rust counterpart interns large naturals separately and
keeps small term nodes compact. Search generation no longer excludes large
products or equalities; the bounded linear coefficient limit is unchanged.
Seven closed-arithmetic cases distinguish unbounded evaluation from wrapping.

Boolean comparison is supported in the core checker/interpreter and the
Rust/IR/backends, with all four order pairs. IntegerModel.lean gives explicit
Int.tdiv/Int.tmod logical operations, separate Euclidean finite-bit encoding,
shift/count/truncation/rotation/byte definitions and an executable width/sign
matrix. It is a mathematical model for the method contracts, not integration
of arbitrary integer methods into core dispatch or a preservation theorem.

A separate author derived the widened frontend reference from the accepted
spec, without reading the Rust-stage implementation. Its target matrix and
reported omissions are documented by the implementation task; generic bounds,
logical type-index identity and full proof/permission checking remain gaps.


## 2026-12-02: generic implementation-head foundation

Added `Proverb.GenericHead` for G7a structural overlap, independently of
Rust's binding-environment algorithm. The Lean reference substitutes through
an equation list, renames parameters apart and rejects infinite type trees.
`Reference.Coherence` independently extracts supported frontend heads and
reports P0235, omitting logical positions and preserving ordinary nominal
identity. Missing head representations are explicitly reported, not successes.
This partial definition has executable boundary tests, not a termination or
preservation theorem. It does not add generic declarations to the core model,
validate instance applicability, or implement G8 resolution termination.

## Generic source queries and resolved primitive identity

`Reference.GenericQueries` independently translates source CST declarations
into a private query model. Queries validate reachable metadata, coherence and
size-change termination, preserve source primitives, and normalize conditional
associated outputs. Unsupported requirements/indices stop the query component.
Direct regressions include abstract versus concrete evidence, missing bounds,
unused recursive definitions and omitted-metadata attempts.

Core `targetInt`/`targetInteger` retain resolved usize/isize identity while
fixing their integer width. Eight litmus cases distinguish dispatch, absent
bounds and invalid literal substitution at both supported widths. Fuzzing also
plants invalid widths, out-of-range values and same-layout type mismatches.
Three further cases reject malformed widths in unused annotations.
The model passes 273 litmus cases and 20,000 random cases (13,827 accepted,
6,173 rejected, no accepted undefined executions). These checks are not a
proof of source-to-core preservation or completion of logical generics.

## Generic call requirements and normalized declared evidence

The independent frontend retains generic call obligations through inference and
numeric defaulting. It checks ordinary type arguments, Copy/Discard flags and
instantiated trait requirements in a validated query component. P0225 and error
multiplicity are compared; unsupported logical/where/Drop metadata is reported
as an omission, not a missing requirement. Error suppression follows CST
containment, so separate calls on one line retain separate diagnostics.

The core evidence engine can normalize associated arguments of relevant
scope/supertrait bounds. Raw declared evidence remains first; recursive
normalization runs under an exact-query guard. A circular candidate cannot
manufacture evidence, and a concrete-looking declared trait bound keeps its
associated output abstract. Positive/negative model cases and source execution
cover forwarding this evidence in both compilation profiles and backends.

Short generic member calls now use independent declared-bound candidate lookup
for `T::member` and abstract `Self::member`. Receiver arguments cannot disappear,
and a result type cannot resolve an ambiguous application. The focused source
comparison covers 105 types and 11 errors at each target width with zero differences.

Concrete and generic implementation `Self` paths retain the complete receiver
while selecting ordinary or trait/default members. They do not pass a receiver
value implicitly. Direct reference tests cover ADT and primitive receivers;
source execution also covers `Wrap<T>` and member-owned type arguments.

## Explicit dependent proof-kernel boundary

`Proverb.ProofKernel` translates explicit typed terms and checked definition
sequences to Lean's actual kernel. It admits only the fixed logical prelude;
unknown imported names, user axioms, omitted bodies and circular admissions
cannot supply proofs. Opaque definitions still require checked bodies.
`ProofKernelMain` provides the line-oriented comparison executable, and the model
CI job compares every generated request with the independent Rust kernel.

The boundary corpus covers dependent functions/lets, proof irrelevance at the
same proposition, capture-avoiding substitution, Nat/Bool recursors at several
universes, open constructor equations, opacity and invalid declaration cycles.
This is not yet source logical-member or core certificate integration. The
existing untyped search scaffold remains explicitly separate.

The typed vocabulary now includes natural order, dependent pair projections/eta
and explicit equality transport. K reduction uses the binder context for
proof-irrelevant and eta-equal endpoints. `checkProgram` admits all logical
definitions through the actual kernel before checking runtime code; a nonempty
logical environment without a supplied kernel environment is rejected.

The source comparison rechecks a sealed file interface and an exported law
used by another file. Source opacity is tested separately from successful law
use. This extends the core boundary, not the Lean frontend's source coverage;
typed runtime obligations and logical trait witness integration remain pending.

## Typed runtime postconditions

`TypedPostcondition` derives obligations from scalar bodies, Boolean branches
and direct typed calls independently of Rust. Entry captures survive writes;
calls bind a fresh model result and the exact callee guarantee. Lean's actual
kernel checks each predicate type and certificate; every callee also checks.
This complements ownership and runtime typing and adds no trusted runtime-to-
logic cast. Runtime certificates establish partial correctness, not termination.

Fourteen new core fixtures exercise changed returns/branches/call arguments,
stale captures, wrong model types, missing bodies, invalid certificates, mixed
legacy premises and function addresses. The suite passes 289/289 fixtures.
Omitting certificate checking makes six rejection tests fail; the mutation was
restored. The existing random generator does not yet produce this metadata.
Generic/member witnesses, charters and full model construction remain open.


## Abstract runtime model certificates

`TypedPostcondition` quantifies generic model carriers and applies explicit model
arguments retained by `Generics.substFn`. Its independently derived obligations
include ordinary generic calls, call/branch binder shifts and whole-local disposal.
The planted generator varies model binder positions and promised versus returned
inputs. Actual ownership/type checks remain separate prerequisites; certificates
establish partial correctness at returns. Model-dependent trait interfaces,
aggregate/associated models, member contracts and generic maximum remain work.

## Model-dependent logical trait evidence

Logical interfaces may be families over explicitly named receiver and ordinary
trait-argument models. Lean independently validates binder identity/order and
checks each concrete witness at the applied family type. The planted generator
now combines large-Nat dependent pairs with operation/law families on Nat/Bool;
false dependent laws, wrong models and missing/invalid metadata reject. A second
model telescope case distinguishes Bool/Nat from Nat/Bool. Omitting family-witness
admission makes three rejection fixtures fail and the generated expectations
false; the restored model passes 311 fixtures and both planted generators.
Source family elaboration is checked by rechecking its exact emitted definitions
and witnesses in the actual Lean kernel; this adds no frontend preservation proof.

## Trait evidence in runtime certificates

Typed obligations quantify logical witnesses from declared generic bounds, then
apply the requested models and full trait applications. Concrete selection uses
checked implementation witnesses; an exact declared bound stays abstract even
when its receiver is concrete. Call and branch binders retain this evidence.
The model now has 324 fixtures, including invented/unknown/missing evidence,
two witnesses sharing a Nat model, stale proofs, concrete selection and generic
forwarding. A separate 1,000-case generator varies model positions and invalid
evidence metadata. Allowing a certificate to invent its own bounds breaks two
rejection fixtures and the generated expectations. The restored model passes
all fixtures, three planted generators and the runtime/width checks. This is
partial correctness of represented bodies, not source preservation or totality.

## Typed guarantees on core trait members

Required member predicates check as signatures, without using their absent
body certificate. Defaults and supplied implementations check against their
actual bodies. Exact conformance compares instantiated predicate metadata and
ignores proof implementation identity; calls use the declared predicate. Ten
cases cover required/default dispatch, changed or omitted predicates, changed
returns, unused malformed declarations/defaults/implementations, an inert proof
field on a requirement, and renamed method parameters alongside Self/trait
parameters. All 334 fixtures pass. A 1,000-case planted generator varies model
positions and call values; its result participates in the executable exit code.
Disabling exact predicate conformance makes two rejected cases accept and the
generated expectations false; the restored model passes. Source member-contract
elaboration and comparison-law generic maximum remain implementation work.

## Explicit logical definition equations and module access

The actual Lean kernel checks an opaque dependent pair containing a logical
function and its pointwise equation. Four focused cases accept the equation,
reject a changed argument, reject implicit body conversion, and reject a forged
pair body even when unused. No axiom or kernel rule was added.
`Reference.Unfolding` independently models directional module ancestry and
receiver-constructor identity. Fourteen boundary cases pass; `diff-unfolding`
compares 22,500 Rust/Lean context pairs with no disagreement. The source adapter
still requires independent name/call checks; this is not a preservation proof.
The proof-kernel comparison additionally rechecks source opening certificates,
required member predicates and supplied member certificates. Its 1,000 new
planted opening requests include wrong arguments, implicit conversion and
changed checked bodies. Runtime source openings beyond entry prefixes remain
implementation work, as do the broader generic contracts and maximum example.

## Proof-valued unfolding expressions

Five additional actual-kernel cases check Prop-valued equations, reject treating
an equation as proof of its proposition, reject implicit conversion, and accept
ordinary symmetry and substitution. No propositional extensionality or other
axiom is needed. The source comparison now includes returned, stored and
composed equations, congruence, logical closures, explicit rewriting and helper
arguments in unfold-equations.prvb. Source module authority remains separate
from mathematical kernel validity; these checks are not a preservation proof.


## Basic u32 integer operations

The runtime model and core checker cover remainder, finite-width shifts and
bitwise operations on u32, plus eager boolean bitwise operations. Shift counts
need a proof of `< 32`; remainder needs a nonzero divisor. Left shift discards
high bits. Closed-term normalization agrees with those runtime results.
The primitive generator includes boundary counts, high bits, wrong operand
types and out-of-range literals. New litmus cases also check stale proofs,
wrong result types, all boolean truth tables and the strict shift bound.
This does not introduce the draft RFC 0003 arithmetic/assurance migration.

## All runtime integer widths

The finite arithmetic model now covers signed and unsigned 8/16/32/64-bit
integers and resolved target integers. Explicit operation tags retain width
and sign through interpretation and closed-term normalization. Comparisons
also normalize negative constants. Checked arithmetic aborts outside the
resolved range; division truncates toward zero and checks signed MIN / -1.
Remainder proves nonzero and excludes MIN % -1. Only unsigned remainder
introduces the strict result-below-divisor fact. Shifts take a u32 count,
left shifts discard bits, and signed right shifts use floor division by 2^n.
The width/sign/target litmus matrix and generated invalid operands exercise
these obligations independently of frontend and native code generation.
## 128-bit fixed-width integers

The runtime model, core checker, and source references include i128/u128.
The model retains mathematical values for both signed and unsigned bounds.
The signed minimum, unsigned maximum, width-128 shift bounds, checked
overflow, and rejected signed remainder pair are part of the fixture and
fuzz comparisons.

## Straight-line runtime proof contexts

Typed postconditions now model runtime Unit with `PUnit.{1}` and allow a scalar
call without a typed guarantee by introducing only its arbitrary result. They
do not expose the callee body or fabricate a guarantee binder. Explicit proof
terms admit the checked PUnit constructors/recursor with Lean's universe rules;
neutral-major elimination at universe zero is deliberately not reduced.

An optional independently written straight-line plan records exact requested
runtime boundaries, telescope domains, current and immutable entry captures,
model/evidence binders, and fresh-read availability. Moves preserve old captures
while consuming readability. Erasing the plan recovers the original obligation.
The JSON adapter rejects unsupported metadata rather than dropping it, and its
comparison checks exact contexts rather than only verdicts. Branch joins,
nested source scopes, aggregate/charter models and loops remain outside this
plan. Seven additional litmus cases and plan/kernel/adapter rejection tests
cover these boundaries; this is not a source-to-core preservation theorem.

## Generic kept-loop helper admission

The source helper tests use an explicit temporary for a generic identity call,
then restore the moved-out parameter before a break or backedge. In addition to
checking the reconstructed proof obligation, both cases now pass ordinary
whole-program admission, including ownership and the callee's certificate.
This strengthens helper coverage without claiming automatic source traversal.

## Historical named proof captures

Named source joins can introduce explicitly checked erased arguments for old
values which no current runtime place represents. Dependencies precede their
values; repeated occurrences reuse the same edge images. Known constants and
the proposition's structure remain visible, while current runtime places only
shift under the new logical binders. Every stored witness checks on every
predecessor. Anonymous facts still obey their lexical boundary.

The independent Lean join model and capture tests cover overwritten values,
mixed literal/variable captures, dependent models, nested logical binders,
missing or forged witnesses and stale current-value claims. A separate explicit
snapshot-family helper validates declared capture arguments and lexical owners
for later loop-exit integration. This is checked helper metadata, not runtime
proof storage or a source-preservation theorem.

## Shared source loop heads and exits

The loop model has checked transport from multiple actual entry telescopes to
one source head, including dependent carried models and current template
projections. Source exits keep the original outer context, fresh current values
and named historical evidence. Every supplied edge checks its arguments and
stored witnesses; omitted predecessors, mismatched scopes, changed readonly
captures and forged invariant premises reject. Custom source contexts compose
through existing arm edges without restoring private loop facts.

Template projections beta-reduce only their explicit lambdas before later
source joins, and their witnesses check against the resulting proposition.
Loop effects retain writes by exit kind. Cleanup on a returning path cannot
change a later head; writes on continuing breaks and earlier nested iterations
remain represented. These model helpers do not grant a source-preservation
assumption. Complete Rust source certificates still check as ordinary terms.


The loop-condition helper exports a source proposition only when every exiting
predecessor supplies a checked witness. It abstracts current exit values and
keeps the enclosing lexical owner. Missing witnesses, private iteration values,
nonpropositions and an omitted predecessor reject; an explicit break suppresses
condition export. The helper shares no frontend syntax classifier and is not a
proof that source conditions are preserved. Its independently checked witnesses
are ordinary arguments in the completed loop certificate.


`ProofContextTests.lean` checks dependent open judgements through their ordinary
closed lambda/Pi form in Lean's actual kernel. Unused malformed domains, forward
and escaped binders, a wrong innermost type and malformed claimed types reject.
The Rust performance helper validates every context domain directly; the kernel
adapter additionally compares direct and closed checking for matching prefixes
of existing generated/source requests. It adds no assumption or certificate
form, and final source certificates retain their closed checks.


The source bridge now uses the existing explicit export rule for mixed
runtime/proof block values. `ProofControlTests.lean` additionally exports a
runtime call's guarantee and overwrites its place: the historical witness stays
valid, while retargeting it to the current value rejects. Removing exported
witness admission makes the independent rejection test fail. Frontend lexical
binding-stack bookkeeping is checked by source tests and final certificates,
not assumed to be a preservation theorem.

### Signed integer logical models

Typed runtime obligations and logical trait evidence now map signed fixed-width
and target-width integers to mathematical Int. Native Lean constructor cases
represent exact values independently of the Rust BigInt conversion. The signed
model litmus and generator reject changed signs, false successor claims,
out-of-range runtime operands, Nat certificates for Int values and forged proofs.
Runtime declaration/type identities remain distinct when models coincide.
Int arithmetic and source numeric-expression elaboration are separate gaps.

### Nonrecursive structural logical models

RuntimeModel derives nonrecursive struct models from their actual fields using
checked PSigma products and a nominal marker. The marker retains the source
constructor and phantom model arguments through physical specialization; its
arguments must be closed types even when no certificate uses them. Nested
generic structs preserve binder scope. These are ordinary kernel terms, not
new axioms or runtime identity storage.

Typed postconditions and loop traces model construction and field reads.
Source join/head/exit helpers can infer a captured aggregate's model from its
actual checked value; final core admission still derives the model from the
program declaration. Historical captures survive writes without becoming facts
about the current value. The aggregate litmus family checks field values,
nominal origins, metadata and forged certificates; native tests also cover
phantom arguments, malformed unused types and recursion rejection. Mutating
nominal identity or omitting argument Sort checks makes rejection tests fail.

Ordinary and generic JSON exports preserve model origins through one shared
serializer, with an adapter round-trip test. The plan adapter now accepts the
represented struct declarations and constructor rvalues. Enums, associated and
indexed models, recursive/custom models and partial charter availability remain
unsupported. Fixed helper tests and source-certificate rechecking supplement
the comparisons; no source-preservation theorem is claimed.

Native structural model tests also admit field-observer functions over explicit
model parameters and nested projections, and reject a different projected value.
The source bridge retains declared model receivers through locals, annotated
closures and named free-function results. These are source-type annotations,
not facts supplied to the kernel: final definitions and runtime certificates
still check using ordinary projections. Source field visibility and provenance
construction remain outside the independent Lean parser comparison.

### Nonrecursive enum logical models

EnumModel uses the existing Bool recursor and dependent products for finite
tagged payload sums. RuntimeModel derives each payload from its declaration,
retains nominal origins and phantom arguments, and constructs exact variant
values. The empty enum has an empty model in Type. No new primitive, trust or
runtime identity storage is added. Generic/nested payloads retain binder scope;
recursive and indexed models remain outside this representation.

Typed straight-line and loop obligations now model enum constructors. Native
tests distinguish equal payloads with different tags, nominal declarations,
phantom arguments, malformed unused metadata and physical renaming. Whole
program admission validates enum metadata even without any typed function.
The new family contributes 32 fixed and 1,000 generated core cases. Rust and
native mutations that collapse tags or omit model-argument Sort checks fail.

Independent plan/loop decoding retains enum declarations, constructor values,
model origins and generic linearity. Source certificates are also checked by
the actual kernel. Full core comparison covers 780 fixtures and nine generated
certificate families without disagreement; actual-kernel comparison checks
6,636 terms, 2,288 accepted, and 259 direct contexts. Typed enum matches and
logical match expressions remain unsupported. Ordinary runtime match execution
in the source fixture does not close that gap or prove source preservation.


### Proof-bearing non-loop enum matches

EnumBranch independently derives an arm's payload telescope and selected
constructor equation from the actual declaration. Typed postconditions and
optional control traces quantify all arms in declaration order, while retaining
the original core paths. Coverage, payload arity and binding uniqueness are
checked. Payload cleanup follows explicit end statements; no implicit cleanup
changes core continuation behavior. The source visibility layer recognizes the
selected-variant equation as a control fact, without exporting anonymous facts
learned inside an arm's lexical block.

The family contributes 54 fixed and 1,000 generated cases. Terminal and
continuing arms, out-of-order variants, exact tags/values, malformed coverage and
forged witnesses are covered. A forged proof and body that both pretend a One
arm selected Other are rejected using the actual pattern premise. Mutating that
premise in Rust or native Lean makes the rejection regression fail; originals
are restored. Native telescope, optional-plan erasure and payload cleanup tests
pass. Source fixtures execute checked concrete/generic reconstruction and lawful
non-Copy payload transfer through all three backends and both profiles.

The control comparison includes terminal enum-arm contexts; continuing source
matches have separate integration and kernel-certificate coverage. The loop
adapter still rejects enum matching in loop-bearing typed functions. Logical
match expressions and automatic typed routing for bare aggregate-equality
contracts remain open. This is neither a source-parser comparison nor a
source-to-core preservation theorem.


### Enum arm evidence through loop certificates

Ordinary loop obligations and independent loop traces bind enum payloads and
selected-constructor equations from the actual declaration. All model, input,
postcondition and enclosing-invariant terms shift together. Effect analysis
includes arm writes and moves while carrying only places that existed at the
loop entry. Explicit end statements retain their ordinary cleanup meaning.

Persistent source contexts now have explicit checked enum-arm entry: each
payload binder, model and edge substitution is validated before the actual
constructor premise becomes visible. Source advancement cannot cross an arm or
completed match implicitly. This supports terminal matches, arm returns,
breaks/continues and matches after loops. Continuing shared-value enum joins in
loop-bearing source remain separate work; non-loop matching retains its existing
path checking. Logical match expressions are also still unsupported.

The new family contributes 54 fixed and 1,000 generated loop-cutpoint cases;
all generated arms return. Actual generic source additionally exercises real
backedges, zero iterations, breaks and two physical payload layouts, including
a non-Copy struct. Native trace tests check every local's model and every point's
telescope. Fixed native/Rust arm-transport tests reject wrong models, changed
origins and invalid arm scopes. Source rejection tests cover overwritten enum
values and anonymous facts escaping arm/loop scopes.

Mutation testing initially found that the negative certificate builder embedded
part of the correct obligation, hiding a broken admission rule. The builder now
constructs its entire claimed handler and arm types independently. Substituting
a different selected variant then falsely accepts the planted claim and fails
both Rust and native rejection tests. Omitting the arm-scope gate also fails both
sides' tests. All checks are restored. Comparison and source-certificate tests
do not establish a source-to-core preservation theorem.

Exact loop comparison additionally exposed an early return before recording the
match's own entry point. The ordinary obligation was identical on both sides;
the optional trace omitted only that boundary. The trace now retains it, and a
native regression checks its telescope is still outside the payload scope.

### Checked current values after enum joins

An enum continuation now has a single mathematical current-value binder for
each changed readable place. Every predecessor supplies its actual value and
checks the same model type; this does not require an inhabitant for an arm that
was not taken. Reconstructing a constructor can retain a shared equation to the
original scrutinee. Each edge proves it from actual constructor evidence using
Eq elimination, without adding a kernel constant or trust.

Only actual enum control facts supply implicit reconstruction equations.
Ordinary callee facts and source-learned facts are not promoted this way; named
proofs keep using explicit checked transport. A mutation permitting callee facts
fails the native and Rust regressions. Changed variants/payloads lose the claimed
reconstruction equality, duplicate predecessors and differing scopes reject,
and payload locals do not reappear after cleanup. Arm-local rewrites still end
at their source block.

Source coverage includes three-way joins, generic models, non-Copy payload
transfer, arbitrary scalar results, return-match expressions and matches inside
and after loops. Logical match expressions remain a separate implementation
step. The fixed independent join tests and exact adapter/source-certificate
comparisons do not establish source-to-core preservation.


### Logical enum elimination

`LogicalEnumElimination` builds dependent elimination over the existing finite
sum representation using dependent pairs, Bool elimination and the empty sum's
False projection. It introduces no kernel constant or assumption. The result
motive depends on the actual payload. Native tests check arbitrary scrutinees,
concrete tags, empty payloads, generic payload types, proof motives, nominal
wrapper reconstruction, wrong result types and missing arms, plus 32 generated
finite declarations with varying variants and payload arities. Ignoring a
selected payload fails the native regression; the mutation is restored.

Source coverage now includes explicit model constructors, generic fallback,
proof-valued matches, field observations after matches, empty enum elimination,
and runtime contracts tied to logical matches with explicit source rewrites.
Actual emitted definitions and certificates join the existing Rust/native-kernel
comparison corpus. This is not an independent source parser or a preservation
proof; custom/indexed/recursive models and advanced source patterns remain work.


### Universal logical propositions

`LogicalForallTests` checks the dependent-function representation with abstract
carriers, proposition universes, proof-domain implications and sixteen generated
nested quantifier depths. Changed quantified variables reject. Source fixtures
exercise explicitly applied proofs, contextual proof closures, renamed trait
binders, generic models and source-to-execution erasure. Emitted definitions and
witnesses join the actual-kernel corpus. A Rust source-policy mutation allowing
implicit application of a zero-argument member's quantified result makes its
rejection regression fail; the guard is restored.

The kernel's ability to check proof-domain products does not claim full source
quantifier support. Source proof-domain quantification and existential
propositions remain unsupported, and the no-implicit-instantiation source
policy has no independent Lean frontend parser/reference yet.

### 2026-12-04, direct logical-default recursion is checked before abstraction

The native default-totality regression demonstrates why the kernel's conditional
law template is insufficient to establish source termination: an identity on an
assumed impossible law is a valid conditional term. A direct source self-call
with unchanged arguments and no declared measure is rejected independently of
whether an implementation chooses the default. Resolved declaration and local
parameter identities distinguish it from calls to another law. Native generated
arities, source qualification/parentheses/override cases and weakened-check
mutations cover this boundary.

Changed inputs, declared measures and higher-order recursive references remain
unsupported until actual decreasing recursion is elaborated. In particular a
measure obligation can use an impossible branch premise; the partial checker
does not decide that obligation merely from argument spelling. Mutual and
helper-mediated declaration cycles remain follow-up work. This is a source
policy check, not an extension to the mathematical kernel or a preservation
proof, and does not close the general totality task.

### 2026-12-04, direct mutual logical-default dependencies

An independent finite transitive-closure check classifies all 64 directed
three-member graphs (25 acyclic). The Rust checker uses iterative strongly
connected components and matches the complete native verdict fingerprint. Its
separate 10,000-node chain and disjoint-component tests check stack safety and
exact component membership; these are not language depth limits.

Elaboration builds the declaration graph from resolved Self-member references
in logical default bodies, including references stored in local function values.
Required declarations have no default body edge, and source identity rather
than method spelling determines the target. Mutually dependent defaults reject
whether unused, inherited or overridden. One diagnostic names each component;
failed declaration identities invalidate dependent implementation witnesses.
Self calls still use the separate structural/measure check. Generic helper
expansion and full source totality remain unfinished, and source graph extraction
is not independently parsed by Lean. No new core evidence or trust is added.

The final classifier separates definite calls from possible function-value
cycles. Only definite mutual-call cycles establish a language rejection.
Reference-only cycles remain unsupported (P0300) until higher-order provenance
is checked; storing an unused function is not itself proved to recurse. The
native classifier and source controls cover this distinction.

### 2026-12-04 — logical helper type-identity flow

`LogicalHelperCyclesTests.lean` models declaration calls as substitutions of
source type identities. Finite saturation follows the distinguished abstract
Self through helper parameters, including permutations; a concrete or constructed
type is distinct even if runtime layouts or mathematical models coincide.
Definite calls are separate from stored function references. Fixed controls and
16 generated compositions pass (8 return to the original default). Weakening
parameter propagation fails the native regression, then passes after restoration.
Rust uses parameter-slot graph components rather than this interpreter. Matching
source cases, imports and rendered diagnostics supplement the reference; no
source parsing comparison or source-to-core preservation theorem is claimed.

### 2026-12-04 — replacement of generic values

`GenericOverwriteTests.lean` exercises the existing core ownership and equality
rules before source support. The four Copy/Discard combinations accept replacement
exactly when Discard is available. Omitting the explicit drop, reading the RHS
after dropping its source, or promising the overwritten entry value rejects.
Sixteen replacement chains and stale-value variants exercise repeated lifetimes.
Mutable-parameter cases restore the whole borrowed value without ending its
binding. Weakening the model's Discard guard makes the class matrix fail; the
guard and passing native suite are restored.

The source fixture covers old explicit proofs, Copy and move-only values,
self-assignment, an RHS that consumes its destination, mutable parameters and a
real loop backedge. Actual emitted certificates, source scopes and typed loop
traces enter their independent comparison corpora. This does not constitute an
independent Lean source assignment parser or a dictionary-lowering theorem.

### 2026-12-04 — source initializer divergence

`Reference.Check.letStmt` returns a control fact separately from the type bound
by the pattern. A divergent initializer cannot be made returning by a type
annotation; the enclosing block carries the fact when it has no tail value.
`Reference/LetDivergenceTests.lean` constructs source trees independently of Rust
and covers terminal branch pairs, a surviving branch, nested bindings, sixteen
nested levels, missing initialization and type errors after the terminal binding.
The native helper is built after `lake build reference` so its ReferenceMain
imports use the changed checker. This is frontend type coverage; it adds no core
logic rule or source-to-core preservation theorem.

### 2026-12-04 — explicit model captures

`ExplicitModelTests.lean` checks the independent core plan at the declaration,
move and write boundaries. It distinguishes an uninitialized place and a moved
place from the new owner of the value. A fresh read after a write observes the
new value, and the saved read agrees with the immutable entry model. The source
fixture enters the actual proof kernel and source fact scope comparisons. The
Lean source reference does not parse or elaborate the explicit capture form.

### 2026-12-04 — declared proposition arms in the independent reference

`Proverb.PropCases` gives nonrecursive arms their meaning using existentially
bound witnesses and one alternative per declaration position. A dependent
witness sees the earlier witnesses. Construction requires the selected arm's
condition with those witnesses, and elimination requires every handler to
prove the same proposition. The model concerns arm semantics. Declaration
identity, surface typing, and general recursive admission remain separate.

`PropCasesTests.lean` checks overlapping alternatives, witnesses with dependent
types, incorrect conditions, missing handlers, and the rejection of extracting
a witness as a value. Its native indexed recursive example splits a positive
conjunction into constructor arguments for Lean kernel admission and reconstructs
that conjunction for the source-style handler. A direct recursive field is
admitted and moving the occurrence into an implication hypothesis is rejected.
The polarity control fails when supplied a positive field in place of the
negative one. None of this makes the Rust compiler accept user propositions yet.

### 2026-12-04 — bounded integer snapshots in the independent reference

`Proverb.IntegerSnapshot` distinguishes a bounded unsigned or signed snapshot
from its unbounded mathematical model. It uses the existing `IntegerModel.pow2`
and proves that a signed snapshot agrees with `IntegerModel.fits`. Construction
requires the selected range proof. Projection returns the mathematical value
and exposes its range separately. The tests check both target widths, unsigned
128-bit construction, signed minimum and maximum boundaries, and proof
irrelevance. Widening the signed bound makes the lower-edge rejection test
fail. No compiler snapshot capture or range-certificate elaboration is added
by these definitions.

### 2026-12-04 — finite proposition bundles in source elaboration

The independent PropCases reference proves that curried handlers and the
witness-and-alternative interpretation are equivalent. It covers proof-valued
witnesses and opaque generic interfaces with identical conditions and distinct
predicates. Native tests check construction, exhaustive proof elimination and
forbidden witness extraction. Real emitted certificates reach the actual Lean
kernel separately from these proofs and the source resolver comparison.

### 2026-12-04 — a constructive one-layer view of recursive propositions

PropositionFixedPoint defines the least family closed under a layer and
proves introduction and observation in both directions. The argument needs
only a proof that the layer carries a transformation between predicate
families. For the indexed reachability example, the observation keeps the
recursive proof at the middle and final indices. Lean rejects an attempt to
extract the existential witness and proves that an implication hypothesis
gives a negative layer with no such map. Changing that negative control to a
positive occurrence makes its rejection proof fail. This establishes the
logical reference for one-layer equivalence. Source admission still needs a
strict positivity check and generation of the map.

### 2026-12-04 — curried recursive arm evidence

The independent fixed-point tests prove agreement of the curried reachability
layer with the witness-and-alternative layer. They also check a layer with
disjunction and a recursive conclusion under a dependent universal binder.
The proof maps only positive premises and keeps the arguments of each recursive
claim. Rust source elaboration now emits kernel terms for these shapes. The
actual-kernel comparison separately checks those terms against Lean. The Lean
frontend does not independently elaborate the source declarations.

### 2026-12-05 — shared lifetime projection over concrete storage

`Proverb.SharedProjection` checks the Project part of `life.rules` for
the interpreter's record, enum and array storage. A path extends an existing
address. Its selection witness identifies the field on that record, a payload
of the active tag, or an in-bounds element or range. Given agreement between
the original referent and its captured value, Lean proves agreement at the
new address. The same lifetime key indexes the result, so End excludes a
live read of the projected view. The model assumes the original Read
premise. It does not establish arbitrary user model representations, caller
possession of a permission, or preservation by source elaboration.

## Chapter 13 as relations (`Proverb/CoreSpec`)

Step 1 of `issues/core-conformance.md`. `CoreSpec.Syntax` is the core of
chapter 13 as the spec writes it (one contract per function, one `step`
form, no lifetimes or holes), not the syntax `Check.lean` runs on.
`CoreSpec.Context` gives what the rules stand on: the logic the core is
parametric in (`Logic`), the declarations (`Decls`), the contexts
(`State`), how a place is read and written, and when two places are apart.
`CoreSpec.Rules` states `D; J; G; L |- s : R` as the inductive relation
`Checks`, one constructor per rule. `CoreSpec.Lemmas` inverts the place
rules. `CoreSpec.Examples` instantiates a toy logic and proves, for each
group of rules below, one accepted program and the planted mistake beside
it:

| Rules | Accepted | Rejected |
|---|---|---|
| `core.check.call`, `core.check.return` | a permission passed by value once | passed twice; only borrowed, so left in `L` at `return` |
| `core.check.unpack`, `.take`, `.put`, `.pack` | a permission taken from a field and put back before `pack` | `pack` with the field moved-out |
| `core.check.move`, `.destruct`, `.end` | a struct taken apart, each field moved | a field moved out of a whole struct |
| `core.check.element`, `.apart`, `.call.part` | two elements by `&mut` with a proof the indices differ | the same call without the proof |

The relation covers every statement form of `core.syntax.statements`
except the closure value, and every rule of "Checking statements" except
`core.check.closure`.

### The executable checker

`CoreSpec.Exec.checkFn` decides `FnChecks` for a logic and declarations
whose judgements are decided by an `Oracle`. Each function is named after
the relation it decides. What the relation chooses and the syntax does not
write, the checker computes: fresh variables are `%n`; the locals that merge
as unavailable at a join point are those that differ at some jump to it,
and at a loop head the least set stable under checking the body.
`CoreSpec.ExecExamples` runs it on the programs of `CoreSpec.Examples`: the
verdict, and the rejecting rule, match what is proved there. That the
checker implies the relation is not proved; it is wanted before the checker
replaces `Check.lean`.

### What the litmus corpus uses that chapter 13 does not

`lake env lean --run CoreCensus.lean` counts the departures of
`issues/core-conformance.md` over the 1450 litmus programs. On 2026-12-08,
132 programs use only forms of chapter 13. Of the rest, 1123 use a form or
a contract that step 2 removes (deed step forms 356, `deedContract` 254,
`typedPostcondition` 396, primitive operations as their own form 393), 715
rest on search or matching that step 3 replaces with terms (`let` 227,
logical arguments of a call 579, loops with no head signature 85, arms that
merge with no join point 104), and 26 use a lifetime intrinsic (step 4).
So the model's checker cannot be compared with `CoreSpec.Exec` by
translating programs: for nine programs in ten the translation would have
to do the work of steps 2 to 4. The count is the measure of those steps,
and it reaches 1450 when they are done.

### The checker over the proof kernel

`CoreSpec.Kernel` instantiates the logic with `Proverb.ProofKernel`:
`L |- t : A` closes `t` and `A` over `L` as a telescope and asks Lean's
kernel. A term is a kernel term with named variables of `L` and the struct
forms `t.f`, a struct value and `t{f := v}`, lowered to the projections and
constructor of the product `RuntimeModel` gives a struct. An integer
constant is its bounded snapshot, with the range proof by the recursor at
one size for every gap. Represented so far: `bool`, integers, structs
without type parameters or indices. A permission's snapshot is the unit.
Everything else has a logical type nothing inhabits, so a proof about it is
rejected.

`CoreSpec.Deeds` states the six deed rules (`perm.rules`,
`perm.rules.validate-two.borrowed`) as step signatures. A charter is its
carrier with a witness of `LogicalWitness.charterInterface`; the deed type
is indexed by carrier, witness, asset and stake; `Asset` is an opaque
family. `core.check.step` checks them with no deed form in the core.

A permission record `perm Name(indices) { values; fields }` gives two
steps (`core.syntax.steps`): `Name::new` consumes its permission fields and
gives the record with a proof that its snapshot holds the values;
`Name::open` consumes the record and gives the fields at the values of its
snapshot. The snapshot of a record is its logical values. A value's type
may mention the indices only, for now. Lending one field of a borrowed
record is question 5 of `issues/core-conformance-stages.md`.

`CoreSpecKernelTests.lean` checks thirty-one programs whose proofs are
kernel terms at `return`, at a call and at a step, each accepted program
beside a planted mistake: a field's value, an integer constant, a struct
value, a `needs` proof; for deeds, over the litmus programs' charter of
`bool`, split and join, create, validate, update and validate-two, with
half a deed returned as the whole, a deed used twice, deeds of two assets
joined, one deed passed twice to validate-two, and equal stakes; a deed
dropped, which is accepted because `Deed` is not `!Discard`, beside a
linear permission dropped; and a permission record built, taken apart,
taken apart twice, and returned in place of its field. Seen to fail: with
`hasType` always true, the rejections of a wrong proof are accepted.

Two permission types are equal when the kernel converts their indices
pairwise (`core.check.step`: "equal the declared type given the proofs in
scope"); an equality that needs a proof is a `cast`. Over the one-point
charter this makes every stake equal to every other, so the deed examples
use the charter of `bool`.

`CoreSpec.DeedLitmus` writes fourteen of the model's litmus generators for
deeds, `deedStepProgram`, `deedPairProgram`, `deedCallProgram`,
`runtimeDeedProgram`, `deedResultProgram`, `deedTransferProgram`,
`deedRecordProgram`, `exclusiveRecordFieldCases`,
`runtimeDeedResultProgram`, `recordCallProgram`,
`runtimeDeedInstanceProgram`, `recordCarrierProgram`,
`sharedRecordProgram` and `genericDeedCallProgram`, in
chapter 13 form, case for case and statement for statement. In the third a
permission step has a body and a `deedContract`; here that contract is the
step's one signature, and the body is checked as a function with no
runtime parameters and the result `()` (reading 11 of
`issues/core-relations-readings.md`), against the steps declared before
it. `CoreSpecKernelTests.lean` runs the model's checker on the model's
programs and `CoreSpec.Kernel` on these: all 122 get the same verdict, and
each rejection has the same cause (a consumed deed, a borrowed deed passed
by value, another asset or stake, a name already bound, a proof or an index
the kernel rejects, a step that calls itself, a step with no body, the
address of a step or of a function with a contract). In the fourth a
runtime function takes and gives a deed: the model's `runtimeCall` deed
step is a call. Two of its nine cases have no chapter 13 form: one plants
the model's erased return in a runtime function, and one gives the entry
a deed contract, which no rule of the chapter concerns. In the fifth a step
gives a logical value with its deed or its proof; one case, again the
erased return, has no chapter 13 form. In the sixth the model's `transfer`
with index equalities is `cast` on a deed. In the seventh the model's
local record of deeds is a local of a struct type whose field is a
permission, and its `declare`, `put`, `take`, `pack`, `unpack` and `move`
deed steps are the chapter's own statements; one case is rewritten,
because `unpack` of a moved-out local is a destination in chapter 13 and
not a mistake. In the eighth the model's `borrow`, `borrowMut` and
`release` deed steps on the deed fields of a packed local record are
`hold x = & p`, `hold x = &mut p` and `release x`. In the ninth a runtime
function returns data, a logical value, its proof and a deed, and the
model's `runtimeReturn` deed step is `return`. In the tenth a call moves
a linear record together with the deed its caller keeps in a local record
of deeds, also where the record is `Wrapped<T>`. In the eleventh and
twelfth a function and a record take a type parameter `R: Charter`. A
type parameter in scope is the logical variable `R : Type` and its bound
is the variable `R::Charter`, of the type of the trait's logical members
and laws at `R`; a type argument replaces the two by its snapshot type and
by what its implementation gives (readings 13 and 14 of
`issues/core-relations-readings.md`). In the thirteenth a generic
function reads a record by `&` with a loan of the deed field of its
owner's record of deeds, under `case`, `loop`, `break`, `continue`, an
early `return` and `abort`; a loan is a `hold` of the field and its use
is the logical argument `& x`. One of its fifteen cases is left out: both
arms of a `case` release a hold made before it, which the model accepts
and the relation rejects (reading 15). In the fourteenth a permission
step with a body takes a type parameter `R: Charter` and a second one
calls it at its own parameter. The deed generators not converted rest on
what later stages replace or on an open question: `packedPermissionProgram`
and the permission port cases lend one field of a `perm` record held as a
variable (question 5 of `issues/core-conformance-stages.md`), and the
proof cases (`deedRequiredProofCases`, `deedLoopProofCases` and the like)
use `typedPostcondition` and required proofs (stages D to F). This is the agreement step 1 of
`issues/core-conformance.md` asks for, on the first programs converted;
the rest of the corpus follows as each stage converts its generators.

`CoreSpec.Export` gives a `Kernel.Program` one JSON form, the externally
tagged form serde derives, for comparing the compiler's core with this
checker (question 7 of `issues/core-conformance-stages.md`). The instances
are derived, except the term family's, where the deriving handler fails on
the mutual family. `CoreSpecKernelTests.lean` writes each of the 122
programs as text, reads it back, and asks for the same JSON and the same
result with the same message; with the reader made to drop the
implementations, 32 programs fail. `export chapter13 <dir>` writes the
corpus to `litmus-chapter13/`: `prelude.json` holds what every program
shares (the deed rules, the `Charter` vocabulary, the two witnesses) and
each program's file holds its own declarations after the prelude's, with
this checker's verdict and message. `Charter`, its `join` and `valid`, and
the witnesses for `bool` and the unit are kernel definitions named once,
so a term mentions them by name; inlined, the corpus was 64 MB, and named
it is under 1 MB. `compiler/crates/core/src/chapter13.rs` reads the form
into Rust types, and its test reads every file and writes it back to the
same JSON. CI regenerates the directory and fails if it changed.

The 31 programs that `CoreSpecKernelTests.lean` checked against an
expected rule are now `CoreSpec.KernelLitmus`, a library module, so the
export writes them too: `litmus-chapter13/` has 153 programs.
`compiler/crates/core/src/chapter13/` ports this checker to Rust over the
Rust proof kernel (`kernel.rs` for `CoreSpec.Kernel`, `context.rs` for
`CoreSpec.Context`, `check.rs` for `CoreSpec.Exec`, function for
function), and its test asks for this checker's verdict and message on
every program. All 153 agree.

This is stage A of `issues/core-conformance-stages.md`. Still to come:
enums, sequences, pointers, a permission field whose type depends on a
value of its record, and the runtime members of traits.

### How the contexts are represented

- `G` maps a name to a type, an `Access` and a content. `Access` is how the
  name is held: owned, `lent(M)` for a parameter or hold name, or the modes
  of the components of a tuple an accessor yields.
- An open content records each field's type and whether the enclosing
  obligation is outstanding. `unpack` of a whole place leaves it
  outstanding, `destruct` consumes it, and `unpack` of a moved-out place
  opens a destination that has none (`core.check.unpack`,
  `core.check.construct`).
- `L` is two lists: pure variables, and permission variables with a type, a
  snapshot term and, for a permission the `needs` block lends, its mode. A
  permission passed by `&mut` keeps its name and gets a fresh snapshot,
  which is what `final k` names.
- A place is resolved before it is used: each index operand is evaluated to
  a term. Holds and the overlap rule work on resolved places, so a path is
  fixed at the hold (`core.check.hold`).
- A `&mut` argument's final content is a fresh variable chosen when the
  argument is checked. The write of that variable to the place is done when
  the call returns, or at `release` for the hold of an accessor call. So a
  call and the hold of an accessor call share one rule for arguments
  (`Passes`).
- Writing inside a whole value replaces a whole part and composes
  `Logic.withPart` along the path (`core.check.call.part`). Moving out of,
  opening, or taking from a part of a whole value has no derivation, which
  is how "requires `unpack` first" and the limits on element places are
  stated.
- The places whose variant a `case` arm or a `select` fixed are a list of
  resolved places in the state. A write to a place forgets what was known
  of it and of its parts.

### Readings taken where the chapter leaves a choice

Each is a question in `issues/core-relations-readings.md`. The relation
takes the least committal reading:

1. No closure value, and no tuple-of-places form.
2. `case M p` is given for `&` and `&mut` only.
3. In a `case` by value, an arm that binds nothing leaves the operand
   unmoved, also when the operand is `move p`.
4. A local that merges as unavailable is chosen at the join point and is
   moved-out in its body; a jump may arrive with it in any state.
5. A permission the `needs` block lends must have the same snapshot at
   every jump to one join point.
6. A permission by `&mut` to a step may come back at another type; to a
   call it keeps its type.
7. `[o; n]` needs a `Copy` operand unless `n` is 1.
8. In an accessor, the proofs of `return places` are checked after the
   holds that pass to the caller are released, with a fresh variable for
   each `&mut` component.
9. "Storage reached through a permission held by `&` or `&mut`" is storage
   an accessor yields while borrowing a permission the `needs` block lends.
10. `return` accepts a local that `end` would accept.

### What stating the rules forced

- A pinned deed leaves through `exit` alone, so `exit`'s call is its own
  case of `RValOk` rather than an ordinary call with a side condition.
- The chapter's `G[p@Vi -> ti.payload]` cannot be a new entry of `G`: `G`
  maps locals. The payload is read through the whole place at
  `t.payload`, and the arm records that the variant is known.
- `core.check.put` and `core.check.pack` need type equality "given
  proofs". The relation takes it from the logic as `conv` and `convTy`; the
  chapter does not say which judgement of the kernel this is.

Still open in step 1: the agreement check of `Check.lean` against these
relations on the litmus corpus, and the proof that an executable checker
implies `Checks`.

## 2026-12-09: erased functions in place of permission steps (stage C, RFC 0023)

`CoreSpec` no longer has `step` or `StepSig`. `FnSig.erased` marks an
erased function; a call of one is the core's one call form, assigning a
local of type `()` that then ends (`Stmt.erasedCall`), and `LArgsOk` keeps
the pinned permission out of it in every mode. `FnChecks` adds
`ErasedSig` and `ErasedBody` for an erased function, and `ErasedAcyclic`
states that a program's erased functions call each other with no cycle,
in place of "only steps declared before". The deed rules and the
functions a permission record declares are trusted erased functions.
`Decls` gains `erasable` (logical, `()`, or a struct of erasable fields)
and `root`. The Rust port (`compiler/crates/core/src/chapter13/erase.rs`)
follows message for message on all 161 programs.

What stating it forced: an erased call needs a place for its `()` result,
since chapter 13 has no call statement without one; and the body rule
allows locals of type `()` for that reason. Both are noted for RFC 0023's
core section.

## 2026-12-10: trait values in the core, slice 1 (RFC 0022, chapter 25)

`CoreSpec` gains the trait value forms of chapter 25: the type
`CTy.any binders logicals body`, construction `RVal.anyMk`, the payload
place `Place.anyPayload` (`p@any`) and `Stmt.openAny`, closed by the
existing `pack p using ()`. `Rules.lean` states `core.any.type`,
`construct`, `witness`, `open`, `close` and the return half of `exit`;
`Exec.lean` follows them check for check; `Run.lean` runs them by
`core.any.dyn` (a witness cell before the body's cells, `open` binding
the opened names in the frame as a call binds type arguments, a drop of
the body at the witnesses). `TraitValueTests.lean` checks 15 programs of
`CoreSpec.TraitValueLitmus` against their rules and runs the accepted
ones against their results. They are not exported to
`litmus-chapter13/`: the compiler's checker does not read trait values
yet.

Representation choices, none of them a change to the chapter:
- Binders have no names. A body writes type binder `i` of the trait value
  type `d` levels out as `.param (anyBinder d i)` and logical binder `j`
  as `anyLogical d j` (`%any{d}.{i}`, `%anyl{d}.{j}`, which no source
  name can spell). Equality of types is then plain equality, as chapter
  25 asks.
- `Stmt.openAny` carries the opened place's type. The chapter writes
  `open p as <S..> { s }`; with the type written out, the concrete
  adapter builds the function's scope (`Stmt.openedScope`) before
  checking, so `Decls` answers for the opened names by their binders'
  bounds, as the relational rule assumes. The checker requires the
  written type to be the place's type.
- `Decls.anyType` / `Oracle.anyType` decide `core.any.type`: each binder
  names a declared trait at most once, in declaration order (here, the
  order of `Program.traits`), and a run-time body holds no type binder
  inline by the relation of `types.decl.finite` (`holdsInline`, which now
  looks through a nested trait value's body). It is checked at
  construction: every value of a trait value type comes from one.
- Classes follow `gen.any.class`: `Program.inAny` puts the binders in
  scope as type parameters so bounded, and `Copy`, plain and `Discard`
  are those of the body there. A binder's `Copy` bound is not yet
  recognized (no binder is `Copy`).
- At run time a trait value's size is one cell plus its body's, computed
  with the binders left abstract; a body that held one inline would have
  no layout, which `core.any.type` rules out.

Not in this slice: `Closed` at calls and impl selection (`Instantiates`
has no state), `Closed` results of calls, logical trait values held as
permissions (`core.any.held`), a returned borrow into the payload
(`core.any.exit`'s accessor half; `retPlaces` rejects an open trait value
for now), the opaque kernel type of `core.any.kernel` (a trait value has
no snapshot shape yet), erasure with member tables, and the Rust
checker.

## 2026-12-10: `Closed` in the core (RFC 0022 slice 2, first part)

`core.any.witness`'s "checked wherever a bound is": `ClosedArgs` (the type
argument and the logical index for a parameter listed in `FnSig.closed`
mention no open name) is a premise of `Passes`, of `enter` and of a
function address; a `needs` term for a `Closed` logical parameter is
closed; the names a call binds to results its callee declares `Closed`
join `State.closedVars` (`State.close`, `closedBinds`); and `return`
requires the term given for a `Closed` result to be closed
(`ClosedGives`). `Exec.lean` follows. Five more programs in
`TraitValueLitmus` (20 in all).

Not yet: `Closed` at an application of a struct, enum or trait that
declares the parameter and where an impl with one is selected (the
declarations carry no `closed` list yet), the `Closed` results of an
accessor's `gives`, and the rule that a trait member's own parameters are
not `Closed`.

## 2026-12-10: the kernel's type of a trait value (`core.any.kernel`)

`shapeOfTy` gives a trait value type its opaque kernel type: the constant
`Any#<skeleton>` applied to the snapshot types of the parts the skeleton
abstracts. `anySkeleton` writes the type with every largest part that
mentions no binder replaced by a hole, one hole per occurrence, so
`Any<|S: Show| Box<(X, S)>>` at `X = u32` and the closed
`Any<|S: Show| Box<(u32, S)>>` share a constant. `Program.withAnyTypes`
adds one definition per skeleton the program writes, before the logical
declarations are admitted; a skeleton does not change under substitution,
so those are all the constants checking needs. A trait value has no model
declaration, so its model is its snapshot (`modelImage`, `modelFn` fall
back to the identity), which is "equal snapshots have equal models".

Choices:
- (Confirmed by the owner on a decision card, 2026-12-10: "Opaque
  definition, no new trust".) The constant is an opaque *definition* with body `PUnit`
  (`opaqueBody := true`), not an axiom: the kernel never unfolds it, so
  nothing is known of its values, and no trust is added. The Rust kernel
  must treat `opaqueBody` the same way.
- A hole is passed as the abstracted type's snapshot type, so two
  abstracted types with one snapshot type give one kernel type. Nothing
  can be done with either value, so this identifies nothing observable.

Not yet: a trait value type with a logical binder, or whose
binder-mentioning part has an index term, a logical type or a parameter
array length, has no kernel type here (its snapshot is unrepresented, as
all were in slice 1); abstracting terms needs their types. The exported
program does not carry the added definitions yet (nothing with a trait
value is exported).

## 2026-12-10: logical trait values (`core.any.held`)

A logical trait value is a variable of `L` handled as a permission is.
`Logic.anyLT` gives a logical trait value type its type in `L`; in the
kernel adapter it is the permission type `Any#|<binders>; <logical
binders>| <body>` named by the type's skeleton and indexed by what the
skeleton abstracts (the snapshot types of abstracted types, then the
abstracted terms; `KTm.abstr` replaces every largest part of a term that
mentions no binder and is closed under its own binders). The name does not
change under substitution, so the `L` type of an instance is the instance
of the `L` type, as for every permission type with type arguments.
`Program.withAnyTypes` declares each such permission type, linear exactly
when its body is a linear permission.

`Stmt.anyHold` is the step `x := Any<..>[C..; t..](k)`; `takeAny` and
`putAny` move a logical trait value between `L` and a local of its type;
`open` and `take k := p@any` then take it apart. With owned access an open
trait value whose payload is moved out counts as moved-out
(`core.any.exit`), at a return and for `end`. `CTy.isLogical` holds of a
logical trait value type, so `move` and `:=` reject it. Six more programs
(28 in all).

A logical trait value's snapshot has the unit type, as the snapshot of
every permission without a record has. Chapter 25 as accepted gave it the
opaque kernel type; the owner chose the unit type on a decision card
(2026-12-10, "Unit, like every permission"), and `core.any.held` and
`core.any.kernel` are amended on the design branch.

Not yet: these forms in an erased function's body, a logical trait value
put in a field of an open struct at the field's declared type, and jumps
out of an `open` that leave by moving the payload out.

## 2026-12-10: borrows returned into a payload (`core.any.exit`)

An accessor may return a place in the payload of a trait value it opened
and leave that trait value open. `Unwinds` gains the step `close`: a trait
value place whose payload is whole, with no hold on the payload, is closed
as `pack` closes it (its content at the `open` after read access, a fresh
content otherwise). `retPlaces` no longer asks that nothing is open at the
return; it asks that nothing is open once the holds are released, which is
the rule's "`p@any` is whole except for the places the returned holds
cover". `Yields` asks that the type of each returned place mentions no
opened name, and that a place returned by `&mut` is not in a payload opened
with read access. The executable checker closes every closable place
before the first release and after each one. The caller's side is
unchanged: its hold does not see the open, and the close is checked once,
in the accessor.

Choices here, for review:

- an owned local's trait value is never left open at `return places`
  (the rule says owned access does not occur; the model rejects it with
  `core.any.exit` instead of closing it);
- the new content of a trait value closed after `&mut` access is a fresh
  variable that nothing relates to the returned place's final content, so
  an accessor's `gives` cannot yet state how the trait value changed.

Five more programs (33 in all): `&` and `&mut` borrows into the payload,
run through a call, hold and release; a returned type that mentions the
opened type; an owned trait value left open; a plain `return` with a
parameter's trait value open.

## 2026-12-10: the compiler's checker reads trait values (RFC 0022 slice 3)

The 33 programs of `TraitValueLitmus` are exported to `litmus-chapter13/`
(632 programs), and the compiler's chapter 13 checker gives each the
model's verdict and message. Its trait value parts are in
`compiler/crates/core/src/chapter13/any.rs`.

Two changes to the model came out of the port:

- the permission type of a logical trait value was named with Lean's
  derived `Repr` text of its body, which the compiler cannot rebuild. It is
  now named with `KTm.key`/`KTy.key`, a text defined here (names carry
  their length in bytes, so a key reads in one way), and the compiler
  builds the same key;
- `CTy.instAny` instantiated the bounds of a nested trait value type one
  level too far out. A binder's bounds stand inside the binders, as the
  logical binders' types and the body do (`mentionsAnyBinder` and the
  skeleton already read them so). No program of the corpus has such a
  bound; none changed.

The compiler finds which parameters each declaration holds inline once per
program, when a trait value type first asks (`core.any.type`), and adds the
kernel's constants only for a program that writes a trait value type.
Erasure refuses a program that uses a run-time trait value ("the compiler
does not support a trait value yet"); `erase/tests/chapter13.rs` counts
the 11 accepted programs it refuses.

## 2026-12-18: the sequential machine model (RFC 0082 step 1a, `Proverb/Machine`)

The machine model, Corps and the Heap of RFC 0082, written as definitions
and proved, with no `sorry` and only the standard axioms. The files:
`Charter` (charters and their big joins), `Mem` (blocks, ghost records keyed
by `Loc`, the steps `load`, `take`, `store`, `observe`, `copy`,
`write_bytes`, `birth`, `retire`), `Corp` (books, the Corp laws, the
invariant, `triple_step`, `birth_step`, `retire_step`, `exchange_step`,
`drop_step`, `adequacy`, `no_fault`), `Place` (`reads`, `writes`,
`Replace`, `Place`/`PlaceMut` and the theorems `via_read`, `via_load`,
`via_write`), `Heap`/`HeapOps` (the Heap's stake and books, its Corp laws,
`Grant` as `Place`/`PlaceMut`, `init`, `take`, `halves`, the `try_alloc`
and `free` exchanges) and `Example` (the first worked proof:
`replace_then_drop`).

The worked proof replaces a heap value holding another cell's Grant: the
replace returns the old value, its destructor `take`s from the inner cell
(returns the stored byte), gives the empty cell and token back through
`free`'s exchange, and the retire does not fault; the invariant holds at
every step.

What writing it forced:

**1. `born` needs the alignment.** A Corp's stake for a new block must
record its alignment, or the Heap's books cannot prove that a cell placed
in the block is aligned. `born(a, n, al)` replaces `born(a, n)`.

**2. A new Corp law, `born_live`.** Nothing proved that a `retire` of a
block whose born stake is held cannot fault. The law says: books that
include a block's born stake imply the block is live and tagged with the
Corp. RFC 0082 needs this law.

**3. Simplifications.** `move` (memmove) is left to step 1h with the range
permission; ghost records hold whole values only (no partial overlap); the
Heap puts one cell at offset 0 of each block. None of these changes a rule
of the RFC; each is a later extension.

## 2026-12-18: the machine model in two layers (owner's decision)

The machine model is now two layers. `Machine/Bytes.lean` is layer 0, the
processor's memory: blocks of raw bytes (uninitialized, data, or part of a
pointer), byte-range reads, writes, copies and fills, and the
environment's births and retires. It knows no types, ghost data or Corps.
`Machine/Mem.lean` is layer 1, typed memory: `Values` (types, `encode`,
`decode`, ghost parts), a typed `Block` that extends the raw one with its
Corp and its ghost record, and the typed operations. `Step.lowers` proves
that every typed step is a layer-0 step on the memory with tags and ghost
records forgotten. The Corp, Place and Heap theorems keep their statements.

## 2026-12-18: bulk operations in typed memory (Codex's review of the split)

- Typed `copy` and `write_bytes` take `T` and count values (D145); lowering
  multiplies by `size_of<T>()`, and layer 0 counts bytes. Element `i` of a
  run at `a` is at `Loc.elem a size i`: offset `a + i * size`, cell
  `a.cell + i`, so zero-sized elements stay distinct.
- An empty byte range covers no record (`Block.over` needs `0 < n`); a bulk
  operation on zero values changes nothing (`Step.copy_zero`,
  `Step.writeBytes_zero`).
- A typed `copy` carries each source element's record (copyable only) to
  the matching destination element, so the copy reads back
  (`Step.copy_observe`). `write_bytes` gives each element the type's plain
  ghost part (`Values.plain`) when it has one.
- Every write (store, copy, write_bytes) replaces the records it hits and
  faults unless they are copyable (D147). `writes` now also promises room
  around the cell (`room`); the Heap meets it because every record of a
  Heap block is at its one cell.
- `Step.lowers` also ties replies: a load's raw bytes decode to its value
  with its record, and a birth returns the same block at both layers.
- `Values` gains `align_dvd_size`; typed bulk operations need their runs
  aligned for `T`.

## 2026-12-18: memory operations in the core (RFC 0082 step 1b)

The core gains `Intrinsic.mem`, one per machine operation of RFC 0082
`mach.model`: `load`, `take`, `store`, `copy`, `move`, `write_bytes`, and
the accessors `via` and `via_mut`. The checker checks only each one's
runtime shape (`memOpOk`); its contract is `foundation`'s trusted
declaration, justified by `Proverb.Machine`. `copy`, `move` and
`write_bytes` count elements of `T` (owner's decision, 12-18).

`Run` gives them meaning over blocks the environment births: the C
library's `aligned_alloc` and `free`, interpreted for bodyless C functions
(pulled forward from step 1e so programs can obtain pointers). A block is
a run of byte-indexed cells laid out as `CoreSpec.Layout` lays out the
type; an access faults when the block is not environment memory, is
retired, is left, or is misaligned, and a copy faults on overlap.

Erasure lowers them to IR reads and writes through the pointer,
`copyBytes`, and two new statements, `moveBytes` (memmove) and `setBytes`
(memset). `via` lowers to the pointer itself. In a shared body the size is
`T`'s record's, and a `Ptr<T>` is read out of the dynamic place that holds
it (`ptrArg`).

`MemRunLitmus` runs 18 programs (13 that return, 5 that fault) at
concrete and generic types; the core, the specialized IR and the shared IR
agree on every one that returns. One gap: the IR does not check alignment,
so the misaligned store that the core rejects runs there.

## 2026-12-25: what the code after a label knows (RFC 0121, build step 1)

`Proverb.AsmLabel` models `asm.label.facts`. Asm code is a graph of points
with an edge for each way out of an instruction. A label knows its `needs`,
and what was known at its branch point but for what the paths between them
change.

- `sound`: what is known at a point is true whenever the code gets there.
- A label has a certificate, the set of points between the branch point and
  the label. One look at each edge checks it, and shows both that every way
  in passes the branch point and what may have changed. `check` is that
  test, and `check_ok` proves it.
- `spec_region` says that the region in the words of the rule has a
  certificate, `region_least` that no certificate is smaller, and
  `names_stay` that a name in scope at the branch point is not declared
  again on the way.
- `text_order_is_not_enough` is a program for which looking only at the lines
  between the two in the text would prove something false.

A kept binding is a part of what the label asks for, as logical variables are
places here. Not modelled: which places have a value, are moved out or lent
at a label.

## 2026-12-25: std's own proofs, checked by Lean's kernel

`Proverb.ProofLibrary` gives Lean's kernel every logical declaration std is
admitted with, in order and with its proof (`cargo xtask diff-library`).
`diff-proof` compares verdicts on small terms, each in a new environment.
This looks at what one environment ends up with, so a wrong proof that got in
through what the compiler's kernel remembers or shares between its workers is
refused here. It also gives Lean two wrong definitions, which must be
refused. `Admitted.define` and `Admitted.induct` are the admission rules both
use.

- A definition that Lean doesn't finish within a limit is tried again with
  its `let`s inlined. Two need it: Lean compares numerals at once only where
  no variable stands for one, and `2 ^ 128` has a name in those proofs.
- The judgements that checking std's function bodies and implementations
  rests on come after the definitions, each closed over its context. An
  equality comes as its proof by reflexivity. Lean checks them with their
  `let`s inlined and refuses none of the 6,858.
- A definition with the type and value of an earlier one is named as that
  one, so that Lean doesn't unfold both to compare them.
- Not checked: judgements of 17 functions that Lean doesn't finish
  (`issues/lean-unfinished-judgements.md`), what the compiler's kernel
  denies, and what Core decides without the kernel, such as moves, borrows
  and permissions.
- `cargo xtask diff-programs` does the same for each single-file example
  program that checks: its own declarations and judgements, after std's. The
  800 programs have 32,404 judgements, and Lean accepts all of them.
- A judgement's `let`s are inlined from the outside in, and shared parts stay
  shared. Otherwise a chain of sums doubles with each one.

## 2026-12-26: several threads (RFC 0134, step 1)

`Machine/Race.lean` proves that threads whose stakes fit together never race
(`no_race`): in an execution as C++20 describes it, if every step is an
exchange that the Corps allow and has the order that chapter 134 asks for,
accesses that conflict are ordered. `Apart.lean` says what a Corp proves for
that (`corp.apart`) and proves it for the Heap. `Threads.lean` puts such an
execution on the memory of chapter 82: all books hold before each step, no
step faults (`threads_safe`), and nothing uses a block before its birth.

`Protocols.lean` proves a lock, `Arc`'s counts and a queue in a ring with the
rule, and that the rule refuses each with a weaker order. `RaceExamples.lean`
has the race that such an order allows.

What the proofs changed in chapter 134 (RFC 0160):

- The clause for a `Relaxed` step that takes a claim let a thread use it
  twice and race (`Twice.race`).
- `corp.apart` spoke of stakes that are valid together. For the Heap that is
  too much: two overlapping cells are valid together (`valid_overlap`), but
  no books accept both.

Assumed, not proved:

- A claim to an atomic step says that the place was made and is not ended
  (`Exchanges.base`).
- The steps have one order that agrees with happens-before and in which no
  step sees a later write. C++20 lets a `Relaxed` load see one.
- The three protocols are proved step by step, not yet as Corps with blocks
  of their own.

## Bytes read as another type, and `coerce` (RFC 0111, proposed)

`Machine/ByteViews.lean` proves what `transmute` and the views promise in the
machine model. Valid bytes decode to one value, for a target with padding too;
`Gap` is such a type, and shows that `ByteRepr` leaves it out. A run of values
is one list of bytes, so a view may cut its elements or join them. A write
through a part of a view changes the bytes of that part alone, two apart may
be done in either order, and the place then holds the values of the new bytes.

`Coerce.lean` proves every row of `coerce.match`'s table and its laws from what
the rule means by parts. It also shows what the rule must refuse: elements of
empty arrays that match, and an array of empty arrays as an empty one.

Not proved here: that a value's bytes and logical fields decode to the one with
the same parts at the other type, that the bytes of the scalars are right, and
`check`, which the derive writes. A type over the size limit is not in the
model of `Coerce.lean`.

## 2026-12-26: shorter proofs that a result is in range

`primValue` proves that a result fits its integer type from `x + 1 <= 2^w`
with `Nat.le_of_succ_le_succ'`, and the way back with `Nat.succ_le_succ'`. It
went through `Nat.ble` before, and a kernel had to unfold `x` to see that the
two decisions are the same. `numeralLe`, for literals, is now a decision that
the kernel computes, no recursor over the difference.

Lean's kernel finishes every judgement of std since then, so `diff-library`
has no list of those it doesn't finish.

## 2026-12-27: the frame of a function that may wait (RFC 0175)

`FiberFrame.lean` has the checker for the layout of a frame in a fiber's
block, and `sound`: a function that passes has no trace that isn't one of the
same function with separate storage for every variable. `FiberFrameTests.lean`
breaks each condition once.

It began as the model of 2026-12-08 for split stacks, which was never merged.
A fresh reader of RFC 0175 showed that it didn't cover cut functions. New are:

- calls that can't wait: registers survive them, and they may still write a
  variable whose address is out;
- the address of the caller's next piece, at the start of the frame, which a
  return reads;
- stores of several bytes at once. Before, only a variable of one cell could
  become live by a store;
- a loan that ends while the contents stay (`unlend`);
- no two variables lent to one call share a byte. `sound` doesn't need this,
  as a call is one step in the model. `lent_apart` says what it is for.

Not in the model: blocks that are added when one is full, and that a lent
variable lies below the extent, which the checker asks for all the same.

## Shared fragment verdicts

Build the existing compiler tools once, then run the shared rules on the
compiler's syntax trees from the repository root.

```sh
(cd compiler && cargo build -p xtask -p proverb-driver)
python3 lean/shared-verdict.py core --out /tmp/shared-before.json
# After editing a rule:
python3 lean/shared-verdict.py core --baseline /tmp/shared-before.json
```

Select `typing`, `source` or `lower` to stop at that stage. Use `--only`
to filter paths or `--fixtures` for the review examples. Pass
`--proverb compiler/target/debug/proverb` to compare every readable program
with the compiler. The compiler performs source checks during elaboration
and its pre-Core output can contain holes. The report identifies the
compiler boundary used for each comparison.

The verdict runner uses the executable Core checker with the fragment's
logic. This checker is unproved. The `lake build ElabTests` target builds
the separate `FnChecks` certificates and rule-removal tests. An unsupported
case records the first fragment restriction encountered. A gap records a
missing rule or capability after the adapter could read the program.

The JSON report records the cases that reach each rule and the cases that
pass or fail each declared check. An isolated failure is a rejection where
one observed check fails and its rule is the sole reported reason. A check
with no such case is untested by that criterion. The report does not
instrument the executable Core checker's internal checks.

`Reference/rule-status.tsv` links rules to definitions. The test driver
checks `Reference/rule-revisions.tsv` and names the linked Lean definitions
when their English changes. After reviewing the rule and model together,
record the new revision with `python3 lean/rule_inventory.py --refresh RULE`.
`Reference/rule-unbuilt.tsv` lists decided rules whose build has yet to do
so. A changed rule in it keeps its old revision until then.

Run mutation checks separately from the fast verdict loop. The command
forces each declared check to pass in turn and edits comparison boundaries
in the shared rules and their premise helpers. Each edit builds in a
temporary Lean overlay and runs against the unchanged compiler trees.

```sh
python3 lean/shared-mutations.py --out /tmp/shared-mutations.json
python3 lean/shared-mutations.py --rule types.literal.range --corpus fixtures
```

The report names each edit that changed a verdict, each survivor and any
edit that did not compile. It checks parts without isolated failures first.

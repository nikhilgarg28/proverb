# Macros: can a template be checked once?

A spike for [RFC 0016](../../design/rfcs/0016-macros.md). Run it with
`cargo test --release` and `cargo run --release` in this directory;
`cargo run --release -- sweep` runs the larger search.

## The questions

1. If a macro is checked once where it is defined, can a use that meets
   the macro's stated obligations ever expand to code the ordinary checker
   rejects? Which conditions does the definition check need?
2. Can the names a macro generates be computed before types are resolved,
   independently of the order in which a package's items are processed?
3. Can the contract of a derived `PartialEq` be established once, or only
   for each instance?

## What was tried

One Rust file, no dependencies.

- **An object language**: structs with typed fields, two field attributes
  (skip, rename), three traits, expressions with field access, comparison,
  `if`, `return`, `let`, trait calls, struct literals and vector literals,
  and a checker for it.
- **A macro language**: templates over that language with loops over
  field or argument lists (filtered by attribute, reversed), attribute
  tests, names computed from field names, obligations on one element or
  on a list, a generated struct, generated methods, and expression macros
  with arguments of one type or of many.
- **A definition check** that runs the macro on a representative use (a
  struct with one field of each attribute class per level of loop nesting,
  each field of its own unknown type) and checks the result. It returns
  *checked once* with the structural conditions left for each use,
  *check at each use*, or *rejected*.
- **A property test**: random macros, random uses. For a macro checked
  once and a use that meets its obligations, the expansion is checked
  directly. Any error is a disagreement.
- **Mutations**: each condition of the definition check is switched off in
  turn, and the search must then find a disagreement.
- **A names stage** over three structs whose fields refer to each other's
  generated types, run in all six orders.
- **A toy logic** for the contract "`eq` returns true exactly when every
  field is equal": a truth table with one atom per field.
- **The real compiler**: the code a derive of `PartialEq` would generate
  for a three-field struct, written by hand and given to `proverb check`
  ([partial_eq_instance/lib.prvb](partial_eq_instance/lib.prvb), the last
  of three forms tried).

## The answers

1. No disagreement in 545,612 macros checked once and 3,676,532 passing
   uses (ten seeds). Eight conditions are each needed; the search finds a
   disagreement without any one of them:
   - a loop iteration's `let`s and value are not visible after it;
   - generated names are shown distinct, or checked at each use;
   - a struct literal's coverage of fields is shown, or checked at each use;
   - a placement the check cannot decide sends the macro to checking at
     each use;
   - the representative has a field of every attribute class;
   - an obligation on a list covers only that list;
   - the representative's fields have different types;
   - the representative has as many fields of each class as loops nest.

   The last was not anticipated. The first version of the check accepted a
   macro that compared two different fields of the same class, and the
   search found a struct where their types differ.
2. Yes for a macro that reads only its own item: one result over six
   orders. A macro that asks whether a field's type is known gives two
   results, and the definition check rejects it.
3. In the toy logic, yes: the contract is established on the
   representative and holds on every use tried, and a comparison that
   skips fields is not established once and fails on 8,087 of 20,000
   random structs, each caught when the instance is checked. In the
   compiler, unknown: `proverb check` reports P0300, because methods of a
   trait implementation, `==` on models and a contract stating equality
   field by field are not translated to the core yet.

## What this does not show

- Enums and `match` are not modelled.
- The macro language has no general code. A macro that branches on a
  field's name, a count or a string's contents is outside it, and the
  representative check is not sound for such a macro. The RFC proposes
  checking templates in place instead (decision M15); that check is not
  built here.
- The toy logic is not Proverb's prover, and a fixed representative is not
  an induction over a list of fields.
- The timing printed by `cargo run` compares two toy checkers.

# Macros: does the pipeline hold together?

A second spike, `src/bin/pipeline.rs`, for decision M17 and the review of
the RFC. Run it with `cargo test --release --bin pipeline` and
`cargo run --release --bin pipeline`; add `-- sweep` for the larger
search.

## The questions

1. Can a macro be used in the crate that defines it, with no rule about
   where it is placed and no fixed order of items?
2. Do generated names come out the same whatever is asked first?
3. After an edit, is the incremental result the one a rebuild gives, and
   what is rechecked?

## What was tried

A crate is a set of items: structs that use macros, functions that refer
to names (generated ones included), helper functions that macros call,
and macros. A macro has ordinary code (helpers it calls, names it needs,
the names it generates) and template insides (names the generated bodies
refer to). Nothing is type-checked; an item's check is that every name it
mentions resolves.

Every stage is a memoized query that records what it read: a helper's
value, the check of a macro's ordinary code, the names an item's macros
generate, the table of all names, a lookup, the generated bodies, an
item's check. A query asked for while it is being computed is a cycle.

## The answers

1. Yes. A builder macro, its helper, its options struct, a struct using
   it and a function calling a generated method check together in one
   crate. A macro whose ordinary code needs a name it generates is
   rejected, as are two macros that need each other's output; one needing
   the other's is fine.
2. Yes, under this rule for which macros can run: a macro whose ordinary
   code mentions only written names can; one that mentions a generated
   name can once some struct, all of whose macros can run, generates that
   name. That is a least fixed point, so it cannot depend on order. Over
   300,000 random crates, each asked in five orders, the generated names
   and their owners, the generated bodies, the accepted items and the
   colliding names all agree.

   The first version used a different rule: search the expansions for the
   name and skip one that leads back to the asking macro. An external
   review pointed out that the test compared too little. With bodies and
   collisions added to the comparison, that rule was shown to depend on
   order when several macros wait on each other, and it was replaced.
3. Yes: 30,000 random crates with 30 random edits each (changing, adding
   and deleting items, with macros whose generated names can collide with
   each other and with written names) match a rebuild after every edit,
   on everything in the comparison above. Not recording that a macro read
   its helper, or that body generation read the macro, is caught as a
   stale result. Three corrections to revalidation were found on the way:
   a dependency still being computed counts as changed; a result computed
   inside a cycle is not kept; what it read is passed up.

   On 2,000 structs using one macro and 2,000 functions calling generated
   methods, the queries rerun after an edit:

   | Edit | Reruns |
   |---|---|
   | One function body | that function's check |
   | The inside of the macro's template | every use's bodies; no names, no function |
   | The helper, returning the same value | the helper |
   | A field added to one struct | that struct's names and bodies, the name table, and every lookup of a generated name and every collision test (2,002 each), after which nothing else |
   | The helper, so that every generated name changes | everything that uses the macro or a generated name |

   The fourth row is a cost of keeping one table of names. Two separate
   remedies: an index of names updated from the difference between an
   item's old and new names, so a lookup depends on its own entry; and
   macros that state the pattern of names they generate, so unrelated
   macros need not run to answer a lookup.

Readiness says a macro can run; it does not say its names are free. A
macro that becomes able to run in a later round and then generates a
name another has generated is reported as a collision, and tested.

Two things the names stage must not do are enforced and tested: it cannot
read a type, and the body stage cannot add a name the names stage did not
produce. A generated name that is already taken rejects the item that
generated it and is reported for the crate.

## What this does not show

- No code is type-checked, so nothing here measures the cost of checking
  a macro's ordinary code early.
- Times are of string tables in a toy and say nothing about the compiler.
- One crate only; no signatures crossing crates.
- No parallel execution.
- Renaming an item is covered only as a deletion and an addition.

# Macros: what must a use still check about ownership?

A third spike, `src/bin/quote.rs`, for decision M19. Run it with
`cargo test --release --bin quote` and `cargo run --release --bin quote`.

## The question

A template places argument expressions into code of its own. Arguments
move values, borrow places, use permissions and can return. Which part of
ownership checking can be done once for the template, and what must each
use still check?

## What was tried

A small language with integers, a resource type that is moved, shared and
exclusive borrows that last for the scope of the variable holding them,
two permissions that must be held as on entry at every exit, `if`, early
`return`, a body run twice, and blocks. It has a checker and an
interpreter.

A macro takes value arguments (expressions), place arguments (a variable
it may borrow, move or assign) and may expose one binder to its
arguments. Its template has locals of its own, which no argument can
name, and quotations that are stored, passed through a helper and placed
later.

- **At the definition**, the template is checked once with its arguments
  abstract, and its *residue* is kept: everything it does that an argument
  could observe. That is each placement of an argument, in order;
  operations on argument places and on the exposed binder; permission
  operations; early returns; and the branches, repetition and scopes
  around any of those. The template's own computation is dropped.
- **At a use**, the residue is checked with the real arguments, by the
  ordinary checker. The expansion is not checked.

Success criteria, each a test:

- **Safety.** What the definition check and the residue accept, the
  ordinary checker accepts on the full expansion.
- **Behavior.** The expansion is run, then the residue is run taking the
  same branches. They must agree on which arguments ran, in what order
  and how often, on permission operations, on resources consumed, on
  whether it returned early, and on the resources and permissions left.
- **Useful acceptance.** Named valid uses must be accepted, and the
  random search must accept many.
- **Scope.** A stored quotation placed after its binder is rejected.
- **Sensitivity.** Each part of the residue is removed in turn and a
  counterexample must appear.
- **Cost.** Checker nodes visited at the definition and at a use.

## The answers

Eleven hand-written cases, each with a use that must pass and (where one
exists) a use that must fail, behave as intended through the residue and
by expansion: a borrow held across a later argument; a borrow that ends
first; two arguments consuming; a place moved by the template before a
later argument; a permission released between arguments; a permission
passed from one argument to the next; an argument returning while the
template holds a permission; an argument placed twice; an argument's
result kept across a later argument; an exposed binder; a template
returning past an argument's permission.

Over ten seeds: 300,000 random macros, 257,019 accepted at definition;
3,600,000 uses, 1,331,554 accepted through the residue and compared with
the expansion. No disagreement on safety or behavior. In this model the
residue is also exact: no use is accepted by expansion and rejected
through the residue. (The first version rejected 43,667 such uses,
because a branch of the residue was given a value type. That is fixed.)

Removing any of these from the residue produces a counterexample: moves
and assignments of argument places; borrows of argument places;
permission operations; early returns; every placement of an argument
after the first. Accepting an unbound name at the definition does too.

What a use costs, in checker nodes:

| Placements | Template's own statements per placement | Nesting | Definition | Use, residue | Use, expansion | Saved |
|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 8 | 12 | 12 | 0% |
| 1 | 10 | 0 | 128 | 12 | 72 | 83% |
| 1 | 100 | 0 | 1,208 | 12 | 612 | 98% |
| 4 | 10 | 0 | 494 | 39 | 279 | 86% |
| 16 | 10 | 0 | 1,958 | 147 | 1,107 | 86% |
| 4 | 10 | 8 | 542 | 47 | 303 | 84% |
| 4 | 0 | 0 | 14 | 39 | 39 | 0% |
| 16 | 0 | 0 | 38 | 147 | 147 | 0% |

So:

- **Reused from the definition:** typing of the template's own code,
  ownership of its locals, and the scope of its quotations.
- **Still checked at every use:** each argument in full, at each place it
  is put, against the resources and permissions in force there; the
  template's operations on argument places and binders; its permission
  operations; exits.
- **Simple placement is not what makes this sound.** The residue handles
  an argument placed twice or under repetition. Assuming one placement
  and dropping the rest is unsound.
- **A template that is only placements saves nothing**, since the
  arguments are the cost.

## What this does not show

- Borrows last for a scope. The compiler's are finer.
- No closures, so no argument captured and run later.
- No references stored in values or returned.
- No facts or proofs. In Proverb a template also gives its arguments
  facts (the condition of an `if` around a placement) and takes facts
  from them. A residue for Proverb has to carry those, and how large that
  makes it is not measured.
- Quotations are fixed when the macro is defined. A macro that chooses
  among them by computing on its input is not modelled.
- Work is counted in visits by a toy checker.
- The residue is checked by the surface checker. Core checking of the
  expansion is a separate matter and stays.

# Macros: do facts crossing a template leave anything to reuse?

A fourth spike, `src/bin/facts.rs`, for decision M19. Run it with
`cargo test --release --bin facts` and `cargo run --release --bin facts`.

## The question

The third spike dropped a template's own computation from what a use
checks. But private computation can supply facts an argument needs, and
an argument can supply facts the template needs. With facts in play, what
must the residue keep, and is anything left to save?

## What was tried

Integers only, no resources. Places are versioned by substitution, so a
fact is about the value a place had when the fact was established and
survives a later write as a fact about the old value. Statements: bind a
local, write a place, give a place an unknown value satisfying a
predicate, require a predicate, branch on a predicate, return. Predicates
are comparisons of linear terms. One small prover serves every route: it
refutes by Fourier-Motzkin elimination, so "proved" is sound for integers
and "not proved" may be a miss. Each path through a branch is followed
separately; there is no join.

- **At the definition**, the template is checked with each argument
  abstract: its result is unknown and it may have written any place. A
  requirement of the template that every path proves there is established
  once.
- **The residue** is what a use must still check: placements; writes to
  places; requirements the definition could not establish; exits; the
  branches around any of those *with their conditions*; and the private
  computation those depend on.
- **The reference** expands the macro and checks everything, without the
  residue.
- Both are also run on concrete inputs. The runs must agree on which
  arguments ran, on the final values of the caller's places and on early
  return, and no requirement the prover accepted may be false when run.

## The answers

Seven acceptance cases, each with a use that must pass and one that must
fail, behave as intended by both routes: the template branches on
`x > 0` and the argument requires it; the argument establishes a fact the
template later requires; the argument changes `x` after a fact about it;
a fact about the old value of `x` survives a write and says nothing of
the new value; two branches establish different facts and one returns; a
fact about an exposed binder; and

```text
n = splice(a);  k = n + 1;  if k > 0 { splice(b) }
```

where `b` requiring `x >= 0` passes and `x > 0` fails when `a` is `x`.
The residue keeps `n` and `k` there, and a residue without private
computation rejects the valid use.

Over ten seeds: 300,000 macros, 284,835 accepted at definition; 3,600,000
uses, 1,679,403 accepted by both routes. Of those, 1,466,881 were also
run and compared; 212,522 could not be run, because no value was found
for a place whose value is only known to satisfy a predicate. No
disagreement on safety or behavior, no accepted requirement false when
run, and no use accepted by expansion and rejected through the residue
(asserted in the test). 115,915 of 274,721 template requirements were
established once at the definition.

Two conditions were found by the tests, not anticipated:

- **An argument's value is checked even when the template ignores its
  result.** The first residue dropped the unused binding and with it the
  check that the argument's value was well formed.
- **What the definition establishes assumes its place arguments are
  different places.** A use passing one place twice is checked by
  expansion instead and gets expansion's verdict: 85,757 such uses were
  accepted and 74,329 rejected. In a compiler the test cannot be
  spelling: a value and one of its fields overlap.

A review found a third, in the harness: the run used wrapping 64-bit
addition while the prover reasons about mathematical integers, so
`x < x + 1` was proved and false at the largest input. The run now uses
integers that cannot overflow, with a test at that input.

Each of these lets something wrong through, as a counterexample shows:
allowing one place twice; dropping the template's requirements from the
residue; forgetting the template's writes, so that a fact about an old
value passes for the current one; assuming at the definition that an
argument writes nothing; accepting a name that has left its scope.
Two weakenings are safe and lose valid uses instead: forgetting what a
kept branch tests (7,663 valid uses rejected in the sample) and keeping
no private computation (20,520).

Work at one use, for a template with one argument's result going through
some private steps before a second argument, and eight requirements the
template can establish for itself:

| Private steps | Fed into the guard of the next argument | Residue size | Use via residue: visits / proof queries | Use via expansion |
|---|---|---|---|---|
| 0 | no | 2 | 5 / 1 | 13 / 9 |
| 10 | no | 2 | 5 / 1 | 23 / 9 |
| 100 | no | 2 | 5 / 1 | 113 / 9 |
| 0 | yes | 3 | 6 / 1 | 14 / 9 |
| 10 | yes | 13 | 16 / 1 | 24 / 9 |
| 100 | yes | 103 | 106 / 1 | 114 / 9 |

With 20 private steps not fed forward, the definition costs 38 once; one
use then costs 44 through the residue against 42 by expansion, two uses
50 against 84, a hundred uses 638 against 4,200.

So, with facts:

- **Saved:** private computation that nothing later depends on, and
  requirements the template proves about itself. The second is the
  larger and more robust saving: proof queries per use fall from 9 to 1
  whatever else is kept.
- **Not saved:** private computation that feeds a condition or a
  requirement that reaches an argument. All of it stays in the residue.
  The residue here keeps each step; keeping the composed term instead
  (`k = n + 100`) would shrink it and is not tried.
- **Fallback to expansion:** one place passed as two place arguments.

Read the cost table narrowly. The eight requirements are simple
identities and neither route did any elimination work on them, so it
shows proof queries avoided, not expensive proofs made cheap.

## What this does not show

- Following every path separately can repeat the rest of the program
  once per path. The compiler joins instead, and its join decides which
  facts remain.
- Keeping a chain of arithmetic as one term may not be possible when each
  step has an overflow obligation of its own.
- Linear integer facts and a toy prover. Proverb's facts, proof terms and
  proof search are not modelled, and neither is the cost of core checking.
- No join of branches: every path is followed. The compiler joins, and
  what a join keeps would change what the residue must carry.
- Not combined with the third spike's resources and borrows.
- An argument's result that is a borrow or a moved value is in neither
  spike.
- The definition treats an argument as able to write every place it can
  name. A finer summary of what arguments may write is not tried.

# The Rust profile

`rust-profile/` holds the generator and the raw `-Ztime-passes` output
behind the table in the RFC's Motivation: `gen.py` writes `src/lib.rs`
(200 structs, 60 enums, derives behind features), and each `tp_*.txt` is
one build. rustc 1.97, two cores, `CARGO_INCREMENTAL=0`. It is one
derive-heavy crate on one machine, and a motivation, not a prediction.

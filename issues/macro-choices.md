# Choices for macros

- **Kind:** decision
- **Status:** open
- **Blocks:** final acceptance of RFC 0016 alongside the refresh decision
- **Rules:** `gen.derive`, `gen.derive.impl`, `gen.derive.shape`, `gen.derive.checked`, `types.class.derive.compiler`, `logic.forms`, `overview.non-goals`, `builtin.syntax`

**Update on 2026-12-29.** [Function generators](../design/decisions/function-generators.md)
replace in-place wrappers. Earlier discussion of R5 and mutable `Fn`
records the previous proposal. The current rule is `macro.use.function`.

## Question

[RFC 0016](../design/rfcs/0016-macros.md) proposes macros as functions the
compiler runs, with templates checked once. These are the choices it
leaves to the owner. M1 to M24 are the first draft's and are decided or
superseded as the log records; section N lists the second draft's
choices, of which N1 to N3, R1 to R5 and N6 to N11 are decided, and N4
and N5 deferred. The [refresh questions](macro-refresh.md) cover
dependencies that subsequently changed.

### M1. Does the structural shape remain?

`gen.derive` says a derive is not a macro, and derivation through the
shape is accepted ([design/derivation.md](../design/derivation.md)).

- **A. Both remain (recommended).** `#[derive(X)]` uses a macro where one
  is registered for `X`, and otherwise a `derive impl`. `gen.derive` is
  reworded. Traits with laws can stay on the shape, where their proofs are
  written once.
- **B. Macros replace the shape.** One mechanism. Every derived proof
  then depends on M2.
- **C. Macros never serve `#[derive]`.** They are attributes and calls
  only.

Blocks: the wording of `gen.derive`, and whether the shape's unfinished
parts ([shape-field-constants](shape-field-constants.md)) are still
needed.

### M2. Proofs owed by a generated implementation

A derived `PartialEq` must meet its contract against the type's model
(`gen.derive.checked`); `Ord` has laws.

- **A. In the template, checked at each use (recommended for now).** The
  code is checked once; the proofs are checked per type. Simple, and its
  cost grows with uses.
- **B. Written once over all fields.** Needs proofs that range over a
  computed list of fields. Not designed; the largest unknown in the RFC.
- **C. Macros may not generate implementations of traits with laws.**

Blocks: any lawful derive written as a macro.

### M3. The compile-time evaluator

Macro code is ordinary functions over strings, lists, closures and local
mutation. [constant-functions](constant-functions.md) is open and lists
three designs.

- **A. A marked subset of ordinary functions, evaluated from checked core
  (recommended).** The second design in
  [compile-time.md](../design/compile-time.md), with its stated cost: an
  evaluator for runtime code.
- **B. Logic functions only.** No evaluator for runtime code; macro
  authors write in the logic.
- **C. A separate small language for macros.**

Blocks: everything. May need its own RFC.

### M4. Core-checking generated instances

If the core checker never sees a generated instance, the template checker
is trusted.

- **A. Checked in release and continuous-integration builds, skipped in
  development builds.**
- **B. Always checked (recommended for the first build; see M17).**
  Nothing new is trusted; every use pays.
- **C. Never checked.** The template checker enters
  [TRUST.md](../design/TRUST.md).

Blocks: the trust entry, and the cost model.

### M5. Sharing one body in development builds

Dictionary passing could run one generic body per macro over a description
of each type. Recommended: later; specialize from the checked template
first, and measure.

### M6. Results of type bare `Expr`

A macro whose result type is not declared runs while the caller's body is
checked, and its arguments are checked without an expected type.
Recommended: allowed from the start. Without it there is no embedded
query language with a computed row type.

### M7. Expressions that escape a binding

Recommended: reject at the macro's definition where it can be seen, and
check again when the macro runs.

### M8. Errors

Working position, recommended by the fourth review and awaiting the
owner:

- A macro returns `Result<T, Error>` for an error it finds. A helper's
  `Err` is an ordinary value its caller can handle; an `Err` returned by
  the macro itself becomes a diagnostic with its span and the use.
- A failed obligation, `require` included, is not a `Result` and cannot
  be observed by the macro.
- A failed use publishes nothing: no declaration it built, and no change
  it made to a `&mut` subject. The paired example is a macro that assigns
  the subject's body and then returns `Err`; the body is unchanged.
- No primitive reports an error as a side effect. Warnings are deferred.

### M9. Options

Recommended: one struct parameter filled from `key = value`, since
functions have no default parameter values.

### M10. How `#[derive(X)]` finds its macro

- **A. The trait names it** in its own declaration.
- **B.** By type: the one macro in the trait's package returning
  `TraitImpl<S, X>`.
- **C.** `#[derive(..)]` names the macro, not the trait.

Working position, recommended by the fourth review and awaiting the
owner: **A**. The association is resolved in the trait's defining scope
and is part of its package signature, so lookup follows it directly:
predictable cost, no change when unrelated macros are added, and clear
errors. It must be readable while declarations are collected, without
checking a body or a generated implementation. Errors to specify: the
association is absent and the trait has no `derive impl`; the macro is
inaccessible; its signature does not fit. Deriving a trait by another
macro is done by using that macro under its own name. The spelling of
the association is open (M13).

Blocks: `gen.derive`.

### M11. The starting operations

`v.bind()`, `f.sig`, `f.args()`, `f.fn_type()`, `require`,
`require_fields`, `add_impl`, `typed`. Recommended as the first set; each
came from writing a worked case.

### M12. The two template rules

A `for` directly inside `$( .. )` collects its body's values. A template
for part of a construct stays inside the `$( .. )` that gives it a
category. Recommended as written.

### M13. Spellings

`macro fn`; backticks around templates; `$( .. )`; `name!(..)`;
`#[attr(..)]`; the names `Decl`, `Code`, `Unknown`.

### M14. Collected items

Recommended: outside this RFC's rules, as a separate design. The sketch is
in the RFC's exploratory section.

### M15. How the definition check is done

The check cannot run `require` on real arguments, so it must treat it as
an assumption about abstract ones.

- **A. In place (working position, recommended by the fourth review).**
  Each template is checked where it is written, with holes at their
  abstract types. A `require` that is always
  executed when the template is reached is an assumption; a helper passes
  one on through its contract. Works for macros written in full Proverb.
  Not yet tested.
- **B. On a representative.** Run the macro on an invented use with one
  field of each kind and check the result. Simple, tested in the spike,
  and unsound for a macro that branches on names, counts or string
  contents.
- **C. A, with B as a cross-check in the compiler's tests.**

Blocks: the rules for what is checked at a definition.

### M16. Classes as macros

The owner asked whether `Copy`, `Logical` and `!Discard`, which the
compiler derives today (RFC 0004), could be macros that only add an
attribute. A sketch:

```proverb
macro fn derive_copy<S>(s: &mut Struct<S>) {
    s.require_fields(Copy);
    s.attrs.add(lang::Copy);
}
```

The derive list would then hold only macros and shape-derived traits, and
the compiler would know an attribute, not a name in the list. It needs: a
`&mut` subject that may add attributes, which the RFC does not allow yet;
`require` on a class as well as a trait; and a decision on `!Discard`,
which is written with `!` and is the absence of a class. No
recommendation yet. Blocks nothing in RFC 0016; it would change
`types.class.derive`.

### M17. Macros and the package signature

[design/performance.md](../design/performance.md) and
[design/compiler.md](../design/compiler.md) (both accepted) fix three
things the pipeline in the RFC has to meet. A package's signature is made
from declarations alone, and its dependents start when the signature
exists, before its bodies are checked. Everything another item depends on
is in the declaration. The item is the unit of parallel work.

Generated declarations are part of a package's signature, so:

1. **A macro's checked form belongs to the signature of the package that
   defines it.** A dependent cannot collect its own declarations without
   running the macros it uses. So a package that defines macros must
   check those functions, and the functions they call, before its
   signature exists. This is a bounded exception to "dependents start
   before bodies are checked", and it is the remaining serial part. It
   should be measured and shown in the compile-time log.
2. **Using a macro in the package that defines it.** The owner wants no
   restriction here, not even a separate module if that can be avoided.
   The proposal is to check a macro on demand, with the same checker:
   - A macro function has two parts. Its ordinary code decides names and
     structure. The insides of its templates are code to be generated.
   - When collecting declarations first meets a use of a macro, the
     macro's ordinary code and the functions it calls are resolved and
     type-checked then, ahead of the rest, and the result is kept. This is
     the same check every item gets, done earlier for these items.
   - The insides of templates are checked in the ordinary type-checking
     phase with everything else, when every generated name exists.
   - If checking a macro's ordinary code needs a name that the macro
     itself generates, directly or through other macros, that is a cycle
     and an error naming the macros involved.

   The cost is that collecting declarations is no longer one pass
   followed by a merge: it can demand the checking of some bodies. An
   alternative, interpreting the macro's ordinary code untyped for names
   and checking it later, would avoid that but gives macro code two
   meanings; not recommended.
3. **An item's cache key** gains the identity of each macro applied to it
   and that macro's arguments.

The rule that generated names and signatures come from the item's own
declaration is what keeps "everything another item depends on is in the
declaration" true; without it the signature would depend on other
packages' bodies.

This also bears on M4. The accepted structure has the core checker see
every program, with a rejection there being the compiler's fault. Filling
a template's holes gives ordinary core, so checking each instance there
adds nothing to what is trusted and leaves the Lean model alone. The
recommendation for M4 changes to B (always checked) for the first build,
with A reconsidered once its cost is measured.

Blocks: where the names stage sits, and the build order of packages.

### M18. How opaque a type is

The RFC makes `Type` fully opaque. The owner is open to relaxing it for
type equality and size. Proposal: a type may be compared, and its size
asked, in code that produces the inside of a function body. It may not be
inspected in code that decides names or signatures, because those are
computed before types are resolved. In the first build this is enforced
when the macro runs: inspecting a type during the names stage is an error
in the macro. A check at the macro's definition can follow.

Blocks: the rule for `Type`'s operations.

### M19. Expression arguments and resources

An expression has more than a type. It may consume a value, borrow a
place, need a permission, establish a fact, or leave by `return` or `?`.
A macro that places an argument twice evaluates it twice; one that
places it under a closure or a loop changes when, how often and in what
context it runs. Requiring a trait of its type settles none of this.

Recommended, as revised after the third review and two spikes. The rule
states an obligation and leaves the method to the compiler:

> A template may reuse checking performed at its definition. Each use
> checks the actual arguments and every obligation that arises from their
> interaction with the template. Whatever the compiler checks in place of
> the expansion must conservatively preserve the typing, binding,
> ownership, permission, control-flow and logical dependencies that an
> argument can affect or observe. A construct that cannot be summarized
> adequately is checked by ordinary expansion. Simple placement may reduce
> the work that remains but is not a condition for correctness. Generated
> core is checked by the core checker as any other core is.

"The template's own computation is dropped" is true only of computation
shown independent of the use. Private computation that supplies a fact an
argument needs, or a requirement that depends on what an argument did,
stays as a residual obligation or is covered by a conditional summary
established at the definition.

Known from the spikes, for the first build:

- Checked at every use: each argument in full wherever it is placed,
  including its value when the template ignores the result; the
  template's operations on argument places and exposed binders; its
  permission operations; exits; branch conditions around any of these;
  the private computation they depend on; requirements the definition
  could not establish.
- Reused: typing and ownership of the template's own code, scope of its
  quotations, private computation nothing later depends on, and
  requirements the template proves about itself.
- Checked by expansion instead: a use that passes one place as two place
  arguments; and, not yet studied, closures over arguments, an argument
  whose result is a borrow or a moved value, and a macro that selects
  quotations by computing on its input.

Blocks: the rules for what is checked at a definition.

### M20. Two stages with different powers

"Names before types" has to be enforced by what each stage can reach,
not by `Type` being opaque. Proposed contract:

- The names stage produces a fixed outline: items, members, signatures
  and implementation heads, with bodies left as deferred generators. It
  can read the item's own declaration and attributes and call ordinary
  compile-time functions. It cannot read a function body's text, an
  expression's type, `typed`, the list of a type's implementations, or
  anything of another item.
- The body stage fills the outline. It cannot add, remove or rename
  anything in it.
- Both are one evaluation of a pure function, cached; values computed
  outside a template and used in both are the same value.

The pipeline spike enforces and tests both halves. Recommended.

### M21. Signatures

`Fn` as drafted cannot carry everything a signature has: the mode of an
accessor's result, the names of contract entries that later entries
refer to, dependent results. Recommended: `f.sig` is a complete, opaque
value owned by the compiler, which can be placed whole and asked simple
questions; the public fields are a summary. A wrapper keeps the
signature and may not need more than the function already has. A mock
serves only methods a function pointer can hold (`fn.pointer.from`), and
the macro reports the others.

### M22. Identity

Names stay strings where a macro computes them. Code built from them
carries what the compiler knows: which field or variant a name refers
to, which scope a local belongs to, where a reference resolves. A field
placed in a template is that field, not its spelling. `Unknown` on a
code value means "of some type the compiler knows", not a zero-sized
type. `v.bind()` returns one structured value whose parts are known to
correspond across two bindings of the same variant, not two lists.
Recommended; this is machinery the RFC understated by calling the value
types ordinary generics.

### M23. Stating the names a macro generates

A macro's return type says what kind of declaration it generates, not
its name. So finding who generates `FooBuilder` means running the names
stage of every item, and the pipeline spike shows the cost: any change to
generated names revalidates every lookup of a generated name. An
optional statement of the pattern would let a lookup ask fewer items and
let an editor answer without running the macro.

Recommended, as revised after the second review:

- Optional. A macro without a pattern still works.
- A checked promise, not a hint: the stated set may include names the
  macro does not emit, and emitting a name outside it is an error.
  Otherwise a lookup could skip an expansion and wrongly conclude a name
  does not exist.
- A small vocabulary: fixed names; a prefix or suffix on the subject's
  name; a prefix or suffix on its field names; and "anything".
- A pattern says where a name lives (`FooBuilder::with_x` is a member of
  `FooBuilder`), and it narrows who may produce a name without picking
  one producer: overlaps and collisions are still checked.

Separately, and whether or not patterns exist, the compiler should keep
an index of names updated from the difference between an item's old and
new generated names, so a lookup depends on its own entry (including a
lookup that found nothing). Patterns save running unrelated macros; the
index saves invalidating unrelated lookups.

### Addition to M18

Type equality and size are answered only for a type with no open type
parameter, and size is the target's. Inside a generic function, asking
about a parameter is rejected, so that a development build passing
dictionaries and a release build specializing cannot differ.

### N. Choices of the second draft (2026-12-10)

The second draft of the RFC records the owner's decisions of 2026-12-10
(see the log). N1 to N3 are decided as recommended, N4 and N5 are
deferred:

| | Choice | Recommendation |
|---|---|---|
| N1 | `macro fn` or `macro` | `macro fn`, as `logic fn` and `extern fn` are written |
| N2 | `#[when(p, a)]` back to `#[cfg_attr(p, a)]`, as part of this work | Yes, with the same meaning |
| N3 | Whether a derive macro may add a type with a computed name (`RequestBuilder`), given that companion functions were cut because their names are not visible | Keep: the name is written in the user's code where the type is used |
| N4 | A typed fold, so a proof chain is checked at the macro's definition | Deferred by the owner to a follow-on RFC |
| N5 | Logical types such as `Nat` as constant arguments | With S7 of RFC 0052 |

Where the M entries above differ from the log entry of 2026-12-10, the
log entry stands: M1 (the shape does not remain), M2 (proofs are written
by the macro from lemmas), M17 (two kinds replace the fixed point), M18
(a body's text is not readable), M20 (no two stages), M21 (no
signatures), M6 (a result of bare `Expr` is rejected), M15 (the
definition check is `macro.template.opaque`), M22 (no `Var::exposed`)
and the part of M24 that kept the shape types.

## Where

[design/rfcs/0016-macros.md](../design/rfcs/0016-macros.md)

## Log

### 2026-12-02, design conversation with the owner

The owner stated what he objects to in macros: their cost to compile
time, from checking at each use and from macro packages forming a serial
prefix of a build. He does not object to their power or to a second
language. He asked for a design with close to the power of Rust's macros
at the lowest compile-time cost.

Positions the owner took while the RFC was drafted, recorded here as his
direction and not as acceptance of the RFC:

- Names are strings with ordinary string operations, not a separate
  identifier type.
- A macro has a function-like signature with typed results; code values
  carry a type where it is known, through generic parameters with a
  default.
- Templates are delimited by a single backtick.
- `$( .. )` is the one splice form, and what is inside it is ordinary
  Proverb.
- Field attributes are always `#[attr(..)]`, a word the compiler
  understands, and their values are typed.
- A trailing variadic parameter is acceptable, as is a dependency on
  defaults for generic parameters.
- No general "items" result; a macro returns declarations.
- A `&mut` subject marks a macro that changes the item it is on.
- No `new` marker for a generated type. An implementation is written in
  full (`impl T { .. }`), and the macro is checked to attach it to the
  right declaration.
- Implementations are two declarations: one for a type alone and one for a
  trait, the second indexed by the trait as a value parameter.
- `&` is a mode and never part of a type. `needs` entries can be borrowed,
  so an entry has a mode.
- The pipeline is accepted tentatively, to be settled by building it.
- For collected items he prefers attributes on statics and one expression
  over a declared registry, as early thinking that needs more design.

Not yet answered by the owner: M1 to M14 as listed.

### 2026-12-03, owner's answers and directions

- **M1:** agrees with A. The structural shape remains beside macros.
- **M2:** to be verified in the spike. His expectation is that templates
  are ordinary Proverb, so proofs can be derived generically, and if not,
  certainly after instantiation. He asked for a `PartialEq` macro with its
  laws to be tried.
- **M3:** agrees with A. Assume the evaluator will be shared with
  functions callable in a constant; that specification is not ready, so
  build an evaluator for macros now and generalize it later, with an
  issue to keep the two together
  ([macro-evaluator](https://github.com/nikhilgarg28/proverb/blob/a2cc104012d8eb4def2b83c1bf8d4046bea88254/issues/macro-evaluator.md)).
- The pull request is to remove the earlier statements and rules that say
  the language will have no macros: that was an older idea, and if this
  design works the constraint is not needed.
- He asked how macros integrate with the native classes such as `Copy`
  and `!Discard`, suggesting they might only add an attribute. Recorded as
  M16.
- He asked how the check of a template can know that a trait holds when
  `require` asserts it: the compiler must interpret that and use the
  fact. Recorded as M15.
- He asked for the spike, in Rust.

### 2026-12-03, spike

[spikes/macros](https://github.com/nikhilgarg28/proverb/blob/a2cc104012d8eb4def2b83c1bf8d4046bea88254/spikes/macros/README.md). On M2: in a toy logic the
contract of a derived comparison is established once and holds at every
use tried; a version that skips fields is caught per instance. The real
compiler cannot check the instantiated code yet (P0300 on trait methods,
on `==` over models and on a contract stating equality field by field), so the owner's
"certainly after instantiation" is untested. On M15: the spike uses
option B and found a condition B needs that A does not, for nested loops.

Still open: M2, and M4 to M16.

### 2026-12-03, owner's direction (later)

The owner allowed `overview.non-goals` to drop "no macros" in this pull
request without an example, noting he will not accept the pull request
until the implementation is done. He also said to spend no more time on
proofs for generated code for now; M2 waits.

### 2026-12-03, reading the accepted compiler structure

Added M17 from design/performance.md and design/compiler.md, and changed
the recommendation on M4 to always checking instances in the first build.
Also noted: the resolve stage already rewrites format literals
([design/printing.md](../design/printing.md)), so a `format!` macro is an
illustration in the RFC, not a need.

### 2026-12-03, owner's answers on M17 and opacity

- Open to relaxing type opacity a little, for size and type equality.
  Recorded as M18.
- M17: does not want macros restricted to crates other than the one that
  uses them. A separate module would be acceptable at worst, and ideally
  not needed. His intuition is that macro functions can be checked in the
  typing phase with everything else. M17's second point is rewritten to
  an on-demand check with cycle detection.
- Terminology is moving to Rust's: a crate is the unit this RFC calls a
  package, and a package is a collection of crates. An RFC for that is to
  be raised. This RFC's wording follows once it lands.

### 2026-12-03, owner's answer on M17 and M18

The owner is fine with either approach for both and left the choice
open, subject to three requirements: a macro can be used in the module
and crate that define it; compile time stays good; and the language is
always sound, even at the cost of some expressiveness.

Taken from that, as the working choice for the rules and the first build:

- **M17:** a macro's ordinary code is checked on demand, by the ordinary
  checker, when collecting declarations first needs it; template insides
  are checked in the typing phase; a cycle is an error. The time this
  adds to collecting declarations goes in the compile-time log.
- **M18:** type equality and size may be used when generating a body, and
  not when deciding names or signatures; enforced when the macro runs.
- **Soundness** does not rest on either. Every generated instance is
  filled into ordinary core and checked by the core checker (M4, option
  B), so a mistake in the template check or in a macro can cause a
  rejection, never an unsound acceptance. Where a construct cannot be
  checked at the definition, it is checked at each use or not offered.

### 2026-12-03, external review and the pipeline spike

The owner supplied a review of the pull request at 194dc8e and agreed
that the pipeline approach should be validated.

Accepted from the review, as new decisions or changes: an expression is
more than its type (M19); the phase boundary needs enforcing by
capability, with `Fn.body.source`, `Expr.ty`, `typed` and implementation
lists as leaks (M20); signatures are incomplete and the mock example
violates `fn.pointer.from` (M21, and a note on the example); hygiene and
the value types need compiler-owned identity (M22); return types do not
state introduced names, which the RFC's comparison with Swift overstated
(M23); type equality and size need a rule for generic code and targets
(addition to M18). Also corrected: the derive example implemented `eq`
under `Eq`, which belongs to `PartialEq`. The profile's generator and raw
output are now in `spikes/macros/rust-profile`.

Agreed and already the position: `require` in place needs more than
statement dominance, and is to stay deliberately incomplete with
fallback; the first spike validates a restricted model and its residual
check reuses the ordinary checker; proofs over generated structure need
an induction principle (M2, parked).

Further points taken for the rules and the build, not yet written up:
cache keys cover the macro, everything it calls, the compiler version,
the target and any tracked file; `design/performance.md` says a body
change rechecks nothing else, which needs an exception for a macro's
ordinary code; the edge cases the review lists become examples; a build
reports which parts of each macro are checked once and which at each
use.

Pipeline spike, `spikes/macros/src/bin/pipeline.rs`: a macro used in its
own crate works; cycles are reported; 300,000 random crates give the same
result in any order of questions; 30,000 crates with 30 edits each match
a rebuild. Three corrections to the incremental scheme and one to the
search for a generated name were found by the tests. It checks no code.

### 2026-12-03, second review and repairs to the pipeline spike

The owner supplied a second review, of df957ad. Taken from it:

- **M19** is reworded: the placement rule is eligibility for cheaper
  checking, not a sufficient condition. The review's counterexample (a
  borrow introduced between two arguments) is in the text.
- **M23** is reworded: optional, checked promises, a small vocabulary,
  and a name index designed independently.
- **The pipeline spike's comparison was too weak**, as the review showed
  with two cases: a stale generated body passed, and a collision was
  detected but every item still counted as accepted. The comparison now
  includes generated bodies, name owners and colliding names; a collision
  rejects the item that generated the name; edits add and delete items;
  and macros can generate colliding names.
- **With the stronger comparison the spike's own rule failed.** "Search
  for the name, skipping an expansion that leads back to the macro" gave
  different results in different orders when several macros waited on
  each other. It is replaced by a least fixed point over which macros can
  run, which the review's last point asks for in other words: skipping is
  an evaluation strategy, and the rule has to be stated independently of
  it. All tests pass under the new rule, including the ten-seed sweep.

Next, agreed by both reviews: a small quotation model with moves,
borrows, one linear permission, branching, early exit and a binder,
comparing definition checking plus use-site composition against checking
the expanded program, with evaluation traces.

### 2026-12-03, quotation spike

The owner asked for the third spike with explicit success criteria:
safety, behavior, useful acceptance, scope, sensitivity to weakening, and
cost. `spikes/macros/src/bin/quote.rs`; results in the spike's README.

In short, for M19: checking the template once and keeping its *residue*
(placements of arguments, operations on argument places and exposed
binders, permission operations, exits, and the control flow around them)
lets a use be checked without the template's own code. Over 3.6 million
random uses the residue accepts exactly what the expansion accepts, and
the two agree on evaluation order, counts, exits and resources left.
Every part of the residue is needed. A use still checks each argument in
full wherever it is placed. Simple placement is neither needed for this
nor sufficient without it.

What this suggests for the rule, not yet decided: state M19 in terms of
the residue, with simple placement as a property that makes the residue
small, not as the condition for soundness. Not covered: facts and proofs
flowing between a template and its arguments, closures, finer borrows.

The owner's pipeline invariant is recorded and tested in the pipeline
spike: readiness establishes that a producer can run, not that a name it
generates resolves uniquely; a producer that becomes ready in a later
round is still checked for collisions.

### 2026-12-03, third review and the facts spike

The owner supplied a third review, of 78d2c79. Taken from it:

- **M19 is restated** as an obligation on whatever is checked in place of
  the expansion, with the review's wording adapted, and without making
  the spikes' slicing part of the language.
- The quotation spike's test now asserts that the residue rejects
  nothing the expansion accepts, as a regression check for that model.
  Its behavior comparison is of resource traces along corresponding
  paths, not of predicate meaning or integer results; its retained-result
  case covers integers only. Both limits are now stated.
- **A fourth spike, on facts** (`spikes/macros/src/bin/facts.rs`), with
  the review's acceptance cases and its example of private computation
  guarding a later argument. Results in the spike's README. In short:
  the residue must keep branch conditions and the private computation
  they depend on; over 3.6 million random uses it accepts exactly what
  expansion accepts and the runs agree; 42% of template requirements were
  established once at the definition. Two conditions were found by the
  tests: an argument's value is checked even when its result is unused,
  and definition-time facts assume distinct place arguments, so a use
  that passes one place twice goes to expansion.
- On cost: the saving that survives facts is requirements the template
  proves about itself, and private computation nothing depends on.
  Computation that feeds a guard around an argument is all kept.

This is the stopping point the review proposed for spikes. What remains
is for the real elaborator: Proverb's own facts and joins, proof cost,
and core checking. `pr-check` still reports the one authorized error for
`overview.non-goals`.

### 2026-12-03, fourth review; the pull request prepared for handover

The owner supplied a fourth review, of 2078a66, and asked for the pull
request to be updated with everything found so far and that review, so
that it can be handed to an engineer to implement.

Repairs to the facts spike, from the review:

- The run used wrapping 64-bit addition while the prover reasons about
  mathematical integers, so `x < x + 1` was proved and false at the
  largest input. The run now uses integers that cannot overflow, with a
  test at that input.
- The fallback for one place passed twice was classified and not
  executed. It now checks the expansion and reports the verdict: 85,757
  such uses accepted and 74,329 rejected in the sweep, each with a test.
- "Compared" overstated. Of 1,679,403 uses accepted by both routes,
  1,466,881 were also run and compared; 212,522 could not be run because
  no value was found for an unknown. These are now counted separately.

Taken into the RFC, which is rewritten as one document:

- A use means its expansion; reuse is the compiler's strategy; core is
  always checked.
- M19's condition for reuse is general: what the definition proved holds
  only where its assumptions survive substitution. Distinct places is one
  assumption, and overlap is not decided by spelling.
- Resources and facts were tested separately. Their combination is an
  integration obligation for the build.
- The performance claim is narrowed: the spike shows queries avoided, on
  requirements that are simple identities, with no elimination steps on
  either route. Following every path separately can cost exponentially;
  the compiler's joins change both cost and which facts remain. Keeping
  a chain as one term may conflict with obligations of checked
  arithmetic at each step.
- M8 and M10 take the review's recommendations as working positions.
  M15 is in place. M21 and M22 replace the older descriptions of
  signatures and of `Unknown`.
- The RFC gains an evidence section, an implementation guide in seven
  steps with a test for each, and a table giving each decision's status.

No further spikes are planned. Rules and examples are next, after the
owner confirms the working positions.

### 2026-12-03, rules and examples; the owner on errors and spellings

The owner asked for the rules and a rich set of examples, in this pull
request if possible. Chapter 19 of the specification has 31 proposed
rules, and `litmus-packages/macros/` has 88 paper cases for them, each
rule with an accepted and a rejected case.

- **M8:** the owner is fine with returning errors. He found it odd that
  examples returned `Err` from macros whose signature showed no `Result`
  and never wrote `Ok`. That was a mistake in the examples, now fixed:
  `macro.error` says a macro's ordinary code is typed as any function's,
  so a macro that can fail declares `Result<T, Error>` and returns `Ok`
  or `Err` on every path.
- **M13:** the owner asked for proposals on how a trait is linked to its
  derive macro, and on spellings generally, to discuss. The rules use
  `derive macro fn` as a working spelling. Proposals are in the pull
  request discussion; nothing is decided.

### 2026-12-03, owner on `Ok`, the derive link, name patterns and names

- **How a template is tied to `Ok`.** A template is an ordinary
  expression whose value is a declaration or code value, so `Ok` wraps
  it like any value. Its category comes from the type expected of it,
  which reaches it through `Ok` from the declared result. `macro.template`
  now also says what happens with no expected type: an item keyword makes
  a declaration, anything else an expression.
- **M10 and M13.** The owner prefers an attribute on the trait, or a
  statement such as `derive <Trait> using <macro>` in the module where
  the trait is defined, over a modifier on the macro. The rules now use
  the statement, `derive X using m;`, as the working spelling. He also
  said `derive impl` feels wrong; see M24 below.
- **M23 is dropped.** The owner asked why macros would declare their
  names statically and called it a step backwards in expressiveness. It
  was only ever an optimization for lookups, and the name index gives the
  saving that matters without restricting anything.
- **`Unknown` is renamed `Any`.** `require` keeps its name.

### M24. Should `derive impl` become a derive macro?

`derive impl` is the accepted form (`gen.derive.impl`) by which a library
says how a trait's implementation for a type follows from the one for its
shape. With macros it is expressible as an ordinary derive macro whose
template is one line:

```proverb
macro fn clone_by_shape<S>(s: Struct<S>) -> Impl<S: Clone> {
    `impl Clone for S { fn clone(&self) -> S { S::from_shape(self.shape().clone()) } }`
}
derive Clone using clone_by_shape;
```

The shape types, their implementations and their proofs stay as they
are; only the `derive impl` form would go, leaving one way to make a
trait derivable. Against: it changes an accepted rule, and a generated
implementation is checked per type where a `derive impl` is checked once
(the body is one call, so the difference is small, but the proof that
the type's contract follows from the shape's would have to be shown to
carry over). Not decided; nothing in RFC 0016 depends on it.

### 2026-12-03, owner's decisions on the derive link, `derive impl` and templates

- **M10 and M13:** `derive X using m;`, written in the package that
  declares the trait. Decided.
- **M24:** retire `derive impl`. `gen.derive` and `gen.derive.impl` are
  revised in this pull request as proposed revisions: a trait is
  derivable when it has a derive macro, and a trait whose implementation
  follows from its shape gets a derive macro that goes through the
  shape. The shape types and implementations for them are unchanged, so
  M1 stands. `types.class.derive.compiler` now says no derive macro gives
  a class. Still to be shown in the build: that the proof a type's
  contract follows from its shape's carries over to the generated
  implementation.
- **Templates:** the owner prefers explicit annotations. A template must
  have an expected type; a `let` that binds one states its type. The
  default by leading keyword is removed.

### 2026-12-03, owner: retiring `derive impl` is build work for this RFC

The owner said the build for RFC 0016 should clean up `derive impl` in
code and in examples and documents. The implementation guide now has
that as part of step 2, with the places to change: the parser accepts
the form in two places and treats it as a plain `impl`, nothing later in
the compiler knows it, and no standard-library source uses it.

### 2026-12-03, owner's walk through the remaining positions

The owner went through the ten working positions one by one. Decided:

- **M4:** always core-check generated instances, in every build. Core
  checking is not that costly; revisit only if profiling shows it.
- **M7:** a static rule at the definition (code mentioning a template's
  variable must not be stored where it could escape), a dynamic check at
  uses, and no dynamic check for a macro whose static check shows no
  escape, so only unusual macros pay for it.
- **M9:** the options are one struct, the last parameter, after any
  variadic, given by `key = value` after positional arguments in both
  attribute and call forms; `Default` is optional, and without it every
  field is given; a top-level `x = 1` in arguments is an option, and an
  assignment argument goes in braces. The options struct must be in a new
  class `Literal` (the owner's name, over `Const` and `ConstParam`),
  modelled on Rust's `ConstParamTy`: structural equality, recursive over
  fields, no floats, permissions, linear types or references (`&` is a
  mode in Proverb), meant for const generics later too. Code values are
  not in it: the owner wanted it to match Rust's class, and found code in
  options unjustified, so code values are positional parameters only.
  The compile-time sequence is `ConstArray`, a compiler-provided type:
  the owner rejected `Vec` because the compiler should not know `std`,
  and asked for a new type. The macro types live in a compiler-provided
  module `macros`. `Prop` is a fourth code kind.
- **M11:** errors are `Error::at(value, msg)` only; the compiler builds
  the diagnostic and there is no `Span` type. One `require`, on a type,
  with an optional message, never inspectable; `require_fields`,
  `require_all` and `all_fields` are dropped. An enumeration of what a
  macro returns `Err` for is in the RFC.
- **M12** (tentatively): the owner proposed building templates explicitly
  by accumulation (`q += `..``) and returning them. Fragments become typed
  sequences (`Stmts`, `Items`, `Fields`, `Arms` ...); a variable shared
  between separately written templates is a `Var` (the owner's name, over
  `Binder`), which has a type, and `self` is a `Var` too. The shorthand is
  `$ident` only, because `$f.clone()` was ambiguous. Code in `$( .. )` is
  ordinary Proverb, and fragments need no new grammar: the parser enters
  the rule it already has. To explore in the build: the ergonomics, and an
  inline accumulating `for` if needed.
- **M15:** in place, with `require` counting only after it in the same
  function; anything undecided goes to per-use checking for that template.
- **M19:** the obligation wording is the rule, in `macro.use.expansion`;
  the table of what is reused is guidance only.
- **M20:** as written, enforced when the macro runs; a check at the
  definition later.
- **M21:** signatures opaque and complete; `named(n)` gives fresh
  parameter `Var`s and `args()` forwards them; a body stays in its own
  function by the scope rule.
- **M22:** identity carried by values; `Var::new` is invisible to argument
  code and `Var::exposed(n)` is visible to it by name (both declare a
  variable; argument code mentioning an exposed name is resolved where it
  is placed, and is checked at each use).

The chapter and its cases are regenerated to these decisions: 34 rules,
121 package cases. The RFC is still `draft` until an adversarial review.

### 2026-12-03, fifth review: consistency pass for handover

The owner supplied a fifth review, of 7ddf59f, which judged the design
ready and asked for a consistency pass first. Done:

- **Hygiene in examples.** `vec`, the options-after-variadic case, the
  cloner, the misplaced `Clone` derive, `join` and the RFC's `serialize`
  connected separately written templates by spelling (`v`, `self`, `out`).
  Each now uses a `Var`. The two remaining fragments that do so are
  deliberate rejections.
- **The proposition example** promised `self.len > 0` from a body that
  returned `true`. It is replaced by a generated constructor whose
  precondition is the proposition, with argument code naming the fields
  through exposed variables, and two rejections: a call that does not meet
  the precondition, and a generated postcondition the body does not
  establish. Hand-written expansions of all three give the stated verdicts
  in the current compiler.
- **Composition.** `macro.fn` now allows a macro's ordinary code to call
  another macro as a function: its result is a value, its `require`s are
  obligations of the outer use, and its `Err` is handled or returned. Two
  cases test the propagation.
- **Options are never positional.** `literal-placed` now gives its options
  by name, and a positional use is a new rejection.
- **Bare `Expr` results** are rejected by `macro.use.call` (M6), with a
  case.
- **Fragment sequence types** are listed by name: `Fields`, `Inits`,
  `Variants`, `Arms`, `Stmts`, `Items`, `Elems`, `Params`, `Args`,
  `Generics`, `Bounds`. Struct-expression fields are `Inits`, separate
  from declared `Fields`.
- **Prerequisites** are explicit in the implementation guide, and the
  evaluator issue has an initial specification for eligibility, budget
  and determinism.
- **Audit by hand-written expansion.** Eleven cases were written out and
  checked; see the RFC's evidence section. Two borrow cases assumed a
  reference held in a local, which Proverb does not have, and were
  replaced by ownership cases whose verdicts the compiler confirms.

### 2026-12-10, review against the current language; the owner's decisions

The first draft and its build (PR #69) were reviewed against the language
as changed by RFCs 0018, 0028, 0036, 0039, 0044 and 0046. The owner went
through the findings one at a time and decided:

- Derives are macros only. `derive impl` is retired and the shape types
  with it. Proofs must work in macros: written as templates, checked
  once, assembled per type with no search.
- A macro body is checked once and each use does as little as possible.
  The check is built on the typed tree. Expansion first was rejected.
- The attribute forms are `#[derive(..)]` on types and `#[wrap(..)]` on
  functions. A `wrap` macro takes `&mut Fn`, may assign only the body and
  adds nothing. No companion functions: their names cannot be seen at
  their uses. Signatures are out.
- Arguments of `name!(..)` are expressions only. A proposition is
  `Expr<Prop>`, not a kind of its own.
- Constant arguments, options and attribute values are of a type that is
  `Literal` and `Structural`; text is `Static<str>` (RFC 0052).
- Two kinds replace the fixed point: macros that add declarations run
  first and may not name generated declarations of their package; the
  rest run after and may.
- Macro code cannot compare types, ask a type's size or read a function
  body's text, so there are no two stages.
- The macro types are ordinary `std` source in `std::macros`, marked as
  language items. The evaluator interprets the erased runtime form.
- Out of this version: `Var::exposed`, an argument's type, converting
  `Expr` back to `Expr<T>`, `needs` on a macro, the values `Static` and
  `Trait`, collected items. Later: `assert!`, `assert_eq!` and `debug!`
  as `std` macros.

### 2026-12-10, proof spike; the owner on the proof chain

A spike at the proof kernel (branch `claude/macro-proof-spike`) showed
lemmas admitted once and a per-type chain of applications accepted by
both kernels with no search. Asked how the chain is checked, the owner
chose: lemmas and written proofs now, with the chain checked per type by
the kernel; a typed fold that checks it at the macro's definition is a
later RFC (N4).

### 2026-12-10, owner on N1 to N3

Asked the three open choices of the second draft, the owner answered yes
to each recommendation: `macro fn` (N1); `cfg_attr` in place of `when`,
same meaning (N2); a derive macro may add a type with a computed name
(N3). N4 and N5 stay deferred.

### 2026-12-10, adversarial review in a fresh session; the owner on R1 to R5

A reviewer with no part in the design read the second draft, chapter 21
and the 124 cases. It ran `cargo xtask check` only; there is no macro
grammar on main. Five findings were choices and went to the owner, one
at a time:

| | Question | Owner's answer |
|---|---|---|
| R1 | What a derive template may do with a field | Only what the macro required. A field's type is opaque, as an unbounded type parameter is; `require` gives its members. Moving, borrowing and storing need nothing. So a use resolves and types nothing of a template |
| R2 | Which code may use templates, `concat` and `std::macros` | Only a `macro fn`. A helper that needs them is a `macro fn`, callable only from one |
| R3 | How options get values when a use leaves one out | Only an `Option` field may be left out. No `Default`. Constant arguments have no `size_of` or `align_of` |
| R4 | How a template refers to what the macro generates | Through the value that made it. Text introduces a name and never looks one up |
| R5 | Where `wrap` may be written | Any function with a body that is not `trusted` and not a `logic fn`: free functions, methods of implementations, default methods of traits, defined `extern fn`s. First written is outer |

The owner asked whether everything is then checked once. Answer given:
names and types of template code, yes; per use there remain running the
macro's code, the requirements, name collisions, the arguments of
`name!(..)`, ownership and the core check of the assembled code, and the
kernel check of a written proof.

Other findings and what was done:

| Finding | Done |
|---|---|
| `param-mode.accept` still declared a companion function | Rewritten as a `wrap`; `Mode` defined in `macro.value.decl` |
| "Declaring macros run before type checking" was not true as written | `macro.fn.tier` states the order; `macro.use.const` limits constant arguments; options run no code; `==` on `Structural` values is the compiler's |
| Compile-time-only code was not delimited; `concat` against `types.static.form` | R2; the revision of `types.static.form` is listed |
| Text spliced where a name is used | R4; the builder cases rewritten |
| "Typed once" had no rule for fields | R1, `macro.template.opaque` |
| A macro's type parameters in ordinary code | Forbidden in `macro.fn.code` |
| Expression templates adding implementations; macro uses inside templates; `Type` macros in signatures | N6 to N8 |
| When requirements are checked; cycles | After the merge; `requirements-in-a-cycle.accept` |
| `macro.template.scope` not decidable as written | Restated as a check at the use that a compiler may discharge at the declaration |
| `macro.template.proof`: what "a fact in scope" matches | Defined; a hand-written model stays open as N11 |
| `builtin.syntax`, `design/derivation.md`, `model` in the attribute set, RFC 0004 | Listed as revisions |
| No `Default` trait | R3 |
| Leftovers in cases: `str` by value, `+` on text, `.ty` on an `Expr`, attribute types without the classes, `generics` | Fixed; `e.require(X)` added (N9) |
| No visibility or cross-package rule | Added to `macro.fn`; two two-package cases |
| `wrap` on `trusted`, `logic`, `extern`; two wraps; attribute order | R5; cases added |
| Hygiene for `break`, `continue`, `?`; `self` | `macro.value.identity`; `argument-break.accept` |
| Reject cases with a second cause | Seven rewritten |
| Withdrawn-rule table named rules that never existed on main | Removed from the chapter |
| The compile-time table read as a result | Labelled as the target; nothing is measured |

Not done: a wrong-chain reject case for `macro.template.proof` beyond
`proof-left-to-search.reject`; the lemma bodies in `written-proof.accept`
are still elided. Both wait for the proof forms of RFCs 0036 and 0046 to
be on main.

### 2026-12-10, owner on derives for generated types (N6)

The author's first answer to the review forbade any macro use in a
declaring macro's template, so a generated type could carry no derive.
The owner: deriving on a generated type is an important use (serde; the
language's own model types), including derives the user chooses, and
one bounded extra round would be worth paying for it.

Settled: a template may write `#[derive(..)]` on a type it declares, run
inside the same use on the value just built, so no round is needed. The
user chooses further derives with a nested `derive(A, B)` among the
macro's arguments, which fills a parameter of type `ConstArray<Trait>`;
`Trait` is a new opaque value like `Type`. The owner chose this spelling
over `derive = [A, B]`, and asked that a duplicate of a derive the
template fixes be an error, as duplicate implementations are, not a
warning. Errors for a chosen derive are reported at the user's entry.
Passing whole attributes through, and attribute values that name
functions and types (what serde needs), are a follow-on RFC. Prior art
read: derive_builder, strum's `EnumDiscriminants`, serde's container and
field attributes.

### 2026-12-10, owner on N7 to N11

Put to the owner one at a time, each with an example.

- N7: yes. A `Type` macro is of the declaring kind.
- N8: yes. An expression macro's template declares no implementation.
- N9: yes. `e.require(X)` on an `Expr` whose type the macro cannot name.
- N10: yes. A macro may compare an argument's `source` text, with the
  text pinned from the first token to the last.
- N11: the author proposed an operation on the subject that requires the
  derived model. The owner asked for a trait that means it, and then
  whether a hand-written model that is field by field in nature could
  satisfy it. Settled: the class `DerivedModel`, given by the compiler
  with `#[derive(Model)]` and not implementable by hand
  (`macro.model.derived`). A trait with a law that a hand-written model
  could prove is deferred: its statement differs per type, so it needs a
  generated obligation or a conversion to the derived model type, and
  the second brings back the shape types this RFC withdraws.

### 2026-12-10, the build of step 1

The build of expression macros that are one template (PR #174) found
three points the text left open.

- B1: a template's kind. The owner chose the parser reading the type
  name as written over a second parse after type checking
  (`macro.template`).
- B2: `return` and `?` in a template. The owner chose to reject them
  where the macro is declared (`macro.template.leave`); the author
  applied the same to a `break` or `continue` that no loop of the
  template encloses.
- B3: `Ok(`..`)` as a macro's result is open; see the RFC.

### 2026-12-10, the build of step 2

The build of the evaluator (PR #174, `compiler/crates/eval`, reference
`lean/Proverb/CoreSpec/TreeRun.lean`) found that the bounds of
`macro.fn.code` were numbers without units.

- The owner chose values that are trees over bytes at addresses for the
  evaluator: a pointer is a local and a path, and only code compiled for
  its exact types is run.
- B4: the owner chose what a step counts (`macro.fn.code`).
- B5: the author defined the bytes of values as the sizes of the locals
  of the calls in progress; the owner has not confirmed it.

### 2026-12-11, the build of step 3

The build of macros that run code of their own (PR #174) is under way.
The owner has confirmed none of these yet; the build follows the
author's choice in each, and each can be changed without touching the
others.

- B6: a parameter that is not code. A parameter of an integer type,
  `bool` or `char` takes a constant argument, for now a literal. Other
  parameter types wait for the macro value types.
- B7: what a splice places. An `Expr<U>` is placed as code of type `U`;
  a value of an integer type, `bool` or `char` is placed as the literal
  that builds it. A variable of the macro's code named in a template
  without `$`, and a variable a template declares named after `$`, are
  errors where the macro is declared.
- B8: what running a macro yields. Each template is a function the
  compiler supplies; calling it yields a value that records the
  template and the values placed in it. An argument that is code is a
  value that records which argument it is. The result of a run is a
  tree of these, and placing it copies each template once per place,
  with nothing typed again. The code of a macro is run with every type
  parameter taken as `()`, since no value of such a type exists while
  it runs.
- B9: how often a macro is run. The result depends only on the macro
  and its constant arguments, because code arguments cannot be looked
  into, so it is computed once for each distinct list of constant
  arguments in a package and placed at every use with that list. A
  macro whose body is one template with parameters placed directly is
  not run at all.
- B10: the order of a package's work. The functions the macros of a
  package reach are elaborated, checked and compiled for the evaluator
  before the rest of the package; then every use is placed; then the
  package is elaborated and checked as before. A macro whose own code
  uses a macro that must be run is refused for now (`macro.fn.tier`
  orders these, and is built after).
- Not built, and a gap to design: a `macro fn` called as a function
  from another `macro fn` with type arguments. The templates of the
  called macro are written over its own type parameters, and the run
  carries no types, so the value a template yields must also record
  the type arguments of the call that made it.
- 2026-12-11: the owner was offered two more general rules for a
  template's kind (expression unless a written type says otherwise, or
  full inference in the type checker) and kept the rule of B1: the kind is
  read from a written type in result position or a typed `let`. B3
  (`Ok(`..`)`) is still asked on its own.
- 2026-12-11: B3 settled with it: no exception for `Ok(`..`)`. A fallible
  macro names its template with a typed `let` and returns `Ok(code)`.
- 2026-12-11: the owner agreed that a `macro fn` may write
  `needs(&Abort)`, granted at each run; an abort ends the run and the use
  is P0907. No other permission (no `Heap`, `Globals`, file system, clock
  or randomness): a macro's result depends only on the macro and its
  constant arguments. Without the `needs`, `abort`, `assert` and the like
  are errors in the macro, reported once where it is declared.
- 2026-12-11: `macro.use.const` restated over the code an argument's
  evaluation reaches (constants' initializers and called functions'
  bodies), not over the argument's syntax, which `slots = f()` got
  around (found by RFC 0058's review). Same intent as R3; no new choice.
  Case option-size-through-call.reject.

### 2026-12-12, the owner's choices after the study "Macros as typed code literals"

The owner walked through the study's questions Q1-Q6 and the build's
choices B5-B10 one at a time. All are decided; RFC 0016 is to be revised
to match.

- Q1: `$for`, `$if` and `$match` fill code in place inside a template:
  the header is macro code, the body is template, placed once per element
  (or for the branch or arm taken), typed once as a generic body. `+=` on
  code values STAYS, as ordinary std `Add`/`AddAssign` on sequence
  fragments (`Items`, `Fields`, `Arms` and the like, not `Expr` or
  `Type`), with an empty value (`Items::new()`, or an empty template
  whose type a typed `let` gives). No macro-specific typing rule: a plain
  `for` in macro code is ordinary code.
- Q2: no flow-tracked requirement facts. A bound on a field is in a type:
  `let g: Some<|T: Same| -> FieldOf<S, T>> = f.require();`, one field at
  a time; `require` is compiler-supplied and typed by its target, and
  checks at the use that the field's type meets every bound. The owner
  ruled out `Fields<S, Same>` and `require(Same)`: a trait is not a type
  argument or a value. `s.fields` is a plain list. This needs the `Some`
  RFC (dyn thread) to allow one hidden type per compile-time value; the
  dyn thread has agreed to carry it (a per-value `Some` type holds
  compile-time values only).
- Q3: any plain `fn` may build code. A function whose signature mentions
  a code type may run only at compile time; the signature alone decides.
  Macro code may call any function that needs no permission but `Abort`
  (RFC 0058's rule for constants). `macro fn` marks only entry points,
  used as `m!(..)` or `#[derive(..)]`.
- Pipeline (asked with Q3): parse once; resolve with names a macro may
  add left pending; check the compile-time closure (macro fns and all
  they reach) first and fully, once, reused by the package; run and
  place; finish resolution; type check the package; evaluate constants
  on demand. The closure is elaborated and checked once.
- Q4: no `Compile` permission: every compile-time-only operation found
  so far mentions a code type. A permission comes with the first
  operation that needs one.
- Q5: template kinds stay read from written types (B1);
  issues/template-kind-inference.md stays `later`.
- Q6: no header fast path in placement. Instead the closure is to cost
  single-digit milliseconds (measured 12-12: about 105 ms on a release
  build, nearly all std setup repeated: elaboration context, std
  admitted again by the Core check, the std elaboration view cloned).
- B5: the bound on bytes counts eight for each scalar the locals of the
  calls in progress can hold (one per number, `bool`, `char` or pointer,
  two per slice, an enum's tag plus its largest payload), the same on
  every target. Built (PR #174, ce595c9f).
- B6: a macro's parameter that is not code is an RFC 0058 const
  parameter: any `Literal + Structural` type naming no generic
  parameter, any constant expression as its argument, evaluated by the
  shared rules.
- B7: a splice places code as code and any `Literal` value as the
  literal that builds it; a macro variable named in a template without
  `$`, and a template variable named after `$`, are errors at the
  declaration.
- B8: type parameters are opaque to macro code: a run's result records
  the type arguments of each template call; macro code that computes
  with a type parameter (`size_of::<S>()`, a trait method on `S`) is an
  error at the declaration.
- B9: a macro runs once per (macro, constant arguments, subject's shape)
  in a package, the shape being names, attributes and field count with
  types opaque; a one-template macro never runs.
- B10 (against the author's recommendation): macro code that uses a
  macro which must run is refused for now; the extra round comes when a
  real case needs it.

### 2026-12-12, the RFC revised to the owner's choices; the author's readings

RFC 0016 and chapter 21 now state Q1-Q6 and B3, B5-B10. Where the
decisions left a detail open, the author wrote the following, for the
owner to confirm or change:

- `concat` takes and gives `Static<str>`, so its signature mentions no
  code type. It is supplied only at compile time: a function that
  reaches it may not be called from run-time code
  (`concat-at-run-time.reject`). This is the one place where something
  other than a signature makes a function compile-time only. The
  alternative is a code type for names (`Name`), which would make the
  signature rule complete at the cost of a second text type.
- `require_with(m)` adds a message; it replaces `require(X, m)`.
- A macro is never called as a function, by any code, a macro
  included. Every former `macro fn` helper in the cases is a plain
  `fn`; a `macro fn` whose result no use form takes is rejected
  (`macro-fn-other-result.reject`).
- A requirement in a `$for` body goes through a helper whose parameter
  is the bounded type: `$(check(f.require()))`
  (`fill-for-required-helper.accept`). A typed binder on `$for` itself
  (`$for g: Some<..> in s.fields`) would be shorter; it is not proposed.
- `Trait` values (`ConstArray<Trait>` for user-chosen derives, N6) stay:
  they are the one place a trait is a value, opaque and placed only in a
  derive list. Q2's rule "a trait is not a type argument or a value"
  was read as applying to requirements.
- B5's bytes are the macro evaluator's own measure; RFC 0058's text on
  constant evaluation speaks of the sizes of values. The two bounds are
  to be aligned when RFC 0058's evaluator is built.
- Cases: 13 rewritten for per-field `require`, 7 for plain helpers, 4
  for B3; `macro-called-at-run-time.reject`,
  `macro-item-in-plain-fn.reject` (now accepted as
  `template-in-compile-time-fn.accept`) and `template-ok-result.accept`
  (now `template-in-ok.reject`) replaced; 27 added (fillers, B6-B10,
  splices, `require` without a target type).

### 2026-12-12, adversarial review of the revision, in a fresh session

The reviewer read the RFC, chapter 21, this issue and the 187 cases
(paper source; nothing runs). Findings and what was done:

- H1 Step 2 checked every macro's closure with no pending name, so an
  expression macro could not name a generated type. Fixed: step 2 checks
  the *declaring closure*; the rest is checked in step 5, still once.
- H2 A type parameter could reach a plain generic helper
  (`sz::<S>()`) and so be computed with. Fixed: it is passed only to
  compile-time-only functions (`type-param-through-generic-helper.reject`).
- H3 The `concat` exception missed function values and trait dispatch.
  Fixed for soundness: reach is `const.eval.code`'s (calls, values,
  selected implementations); `concat-fn-as-value.reject`. Open for the
  owner (decision `concat-name`): keep this reach rule, or give `concat`
  a code-type result `Name` so that signatures alone decide.
- H4 Cases wrote `return` in fragments placed into another template's
  function, and `f.body = ..` was not a stated template position; the
  helper case named another template's parameter. Fixed: cases use a
  shared `Var` accumulator; `return` is allowed under a function the
  same template declares; `f.body` is a template position; the helper
  takes its `Var`s.
- H5 Code values were moved by `+=` and used again. Fixed: code types
  and `Some` values hiding code are `Copy`.
- M1 Filler scoping, per-repetition `Var`s, `$match` subjects and empty
  matches, array lengths, iteration of sequences (`Generic.name`), and
  item positions in implementations: stated in the rules.
- M2 `self` in a free fragment is typed as a place of `S` and placed only
  in a method of an implementation for `S`.
- M3 `require`'s target defined (no inference; a type-parameter
  parameter is not one; the target must be the `Some` form); `Some`
  placement stated; requirements checked under the implementation they
  are placed in. `require-generic-target.reject`.
- M4 "No code of the program runs to build options" now says what B6
  allows: no constructor or `Default` runs; values are constant arguments.
- M5 `const.eval.supplied` revision row added; `ConstArray` and
  `Generic` are code types; `concat` may initialize a constant.
- M6 Run-time code does not instantiate a type parameter with a code type.
- M7 `fill-plain-for-places-nothing.reject` now cites `macro.template`.
- Lows: "where the template is written" wording, `Trait` not passed to
  `require`, "one template" defined, macro and template variables may
  not share a name; four boundary cases added.

### 2026-12-12, the owner on `concat`

Decided (card, 15:20Z): `concat` gives `Name`, a code type, so a
function's signature alone decides whether it runs only at compile time.
Written as `macro.value.name`. The author's readings, for the owner to
confirm: declaration names (`s.name`, `f.name`) are `Name`s; a string
literal whose expected type is `Name` is one, as an integer literal takes
its expected type; `Name::of(t)` converts a `Static<str>` (options,
attribute values, `source`); `Var::new` and `Error::at` take a `Name`; a
`Name` placed where an expression goes is the string literal of its text.
The reach rule and the `types.static.form` revision are withdrawn.
Confirmed by the owner 2026-12-12 15:26Z ("yep sg"): the three readings
above (literals as `Name`, `Name::of`, `Error::at` taking a `Name`).

### 2026-12-13, the owner on what a derive macro gives

Decided (in words, 04:56Z): a derive macro's result is `Impl<S: X>`, and
an inherent implementation is `Impl<S>`; `TraitImpl<S, X>` is gone. The
owner asked whether `Impl<S: X>` is a `Some` type: it is not. Nothing is
hidden, and the bound holds only once the generated implementations are
merged, so it is checked as `require`'s requirements are. Alternatives
put to the owner: a trait-kinded generic `TraitImpl<S, trait X>`, the
trait read from the templates' headers alone (`TraitImpl<S>`), the
derive macro declared in its trait, and `Impl<S> gives(S: X)` (rejected:
`gives` of a bound is not well defined). An `impl Tr` shorthand for
`Some<|T: Tr| -> T>` is the owner's open idea, not decided. Written as
`macro.value.impl`; the litmus cases now write `Impl<S: X>`.

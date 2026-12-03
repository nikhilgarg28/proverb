# Choices for macros

- **Kind:** decision
- **Status:** open
- **Blocks:** the rules and examples of RFC 0006, and any build of macros
- **Rules:** `gen.derive`, `gen.derive.shape`, `gen.derive.checked`, `logic.forms`, `overview.non-goals`

## Question

[RFC 0006](../design/rfcs/0006-macros.md) proposes macros as functions the
compiler runs, with templates checked once. These are the choices it
leaves to the owner. Each has a recommendation; none is decided.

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

Recommended: a macro returns `Result<T, Error>` for errors it finds;
`require` is discharged by the compiler and cannot be observed; there is
no primitive that reports an error as a side effect. Warnings have no
place in this and are deferred.

### M9. Options

Recommended: one struct parameter filled from `key = value`, since
functions have no default parameter values.

### M10. How `#[derive(X)]` finds its macro

- **A.** The trait names it: an attribute on the trait's declaration.
- **B.** By type: the one macro in the trait's package returning
  `TraitImpl<S, X>`.
- **C.** `#[derive(..)]` names the macro, not the trait.

No recommendation. Blocks: `gen.derive`.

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

- **A. In place (recommended).** Each template is checked where it is
  written, with holes at their abstract types. A `require` that is always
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
recommendation yet. Blocks nothing in RFC 0006; it would change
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

## Where

[design/rfcs/0006-macros.md](../design/rfcs/0006-macros.md)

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
  ([macro-evaluator](macro-evaluator.md)).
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

[spikes/macros](../spikes/macros/README.md). On M2: in a toy logic the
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

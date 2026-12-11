# Changelog

What changed in the specification and why. The specification itself states
only the current rules; the history lives here.

## 2026-12-10

### How trait values are written ([RFC 0057](design/rfcs/0057-trait-value-syntax.md))

- The type is written with an arrow, `Any<|S: B| -> Body>`. Its argument
  has the form of a closure's type with a result; the closure type's
  production takes bounds between the bars, and name resolution reads
  the entries as hidden types under `Any` (`syntax.any.type`).
- A pattern introduces names for hidden types with `::<..>`, after `Any`
  and after an alias: `Any::<S>(b)`, `Node<a>::<S>(b)`
  (`syntax.any.pattern`). In an expression `::<` stays an error.
- `gen.any.construct`: `Any<|S: Show| -> Box<S>>(e)` is the constructor
  with its type written.
- The 96 decided trait value examples are respelled with the arrow; no
  verdict changes.
- The owner accepted the RFC on PR #176.

### Trait values in the core (RFC 0022)

- New chapter 25: `core.any.type` (binders by position, one bound per trait,
  bounds in trait declaration order, equality is plain equality),
  `core.any.construct`, `core.any.witness` (open names and `Closed` checked
  wherever a bound is), `core.any.open` (one block-scoped open of a place),
  `core.any.close` (`pack`), `core.any.exit` (including a borrow into the
  payload returned through an accessor), `core.any.held` (logical trait
  values always held in `L`), `core.any.kernel` (one opaque kernel type) and
  `core.any.dyn` (the core's run time carries witnesses; tables are
  erasure's).
- Chapter 13: trait value forms in `core.syntax.*`; `core.check.take` and
  `core.check.put` treat a logical trait value type as a permission type;
  `core.dyn.state` gains witness cells and type bindings in frames;
  `core.dyn.erasure` and `core.dyn.steps` gain the new forms.
- `gen.any.type`: a binder's bound names each trait at most once. Before:
  repeats with different arguments were allowed.
- `core.any.held` and `core.any.kernel`, after acceptance and by the
  owner's decision: the snapshot of a logical trait value has the unit
  type, as a permission's does. Before: the opaque kernel type of its trait
  value type. Found while building the Lean model: the opaque constant
  would have to abstract terms, which needs their types.
- `core.any.open`, after acceptance and by the owner's decision: the
  statement writes the type of the place it opens, `open p: U as <S..> { s }`,
  and is rejected when `U` is not the place's type. Before: `open p as
  <S..> { s }`. Found while building the Lean model: with the type written,
  the opened names and their bounds are known before the body is checked.

### Trait values amended (RFC 0053)

- `gen.any.compile`: a trait value carries the addresses of its witnesses'
  member tables and each destructure is compiled once. Before: one copy of
  each destructure per witness list, which needed the whole program.
- `gen.any.layout`: the body holds no bound type name inline, by the
  finite-types relation. `gen.any.layout.marker` and the derive
  `LayoutIndependent` are removed. Before: a holder declared the marker.
- The class `Prebuilt` is renamed `Closed` and `gen.any.prebuilt` becomes
  `gen.any.closed`. Open names are defined by exclusion: every type, const
  and logical variable except a `Closed` parameter and a logical result
  declared `Closed`. `Closed` may bound const and logical parameters and
  logical results, and not a trait method's own parameters.
- `gen.any.keys`: a trait value type mentions every open logical name its
  witnesses mention. Before: only `using` keys counted, so a generic
  function's lifetime parameter, a closure's parameter or a trait's `Self`
  could hide a key.
- `gen.any.construct`: a destructured type is hidden again only under
  traits of the bound it was destructured with and their supertraits.
- `gen.any.held`: a logical trait value hides what a trait value may hide.
- The owner accepted the RFC on PR #166.

## 2026-12-07

### Trait values (RFC 0012)

- Add trait value types `Any<|S: B| Body>`, built by the type itself as a
  tuple struct's constructor and taken apart by an irrefutable pattern.
  Hidden types are fresh and scoped; bodies are `LayoutIndependent` in them;
  witnesses are exact destructured types or `Prebuilt`; keys a hidden value
  may depend on stay in the type; a trait value's `Held` is a logical trait
  value so arenas can release them.
- Revise `gen.no-dyn` and `core.syntax.none` accordingly.
- The owner accepted the RFC on PR #104. `Some`, tuple structs, type-equality
  tests and frame-local dictionaries remain separate work.

## 2026-12-05

### Local proof assumptions (proposed RFC 0011)

- Specify how a checked trusted body can construct an erased proof with
  `assume!(P)` or `assume!(_)`, and how the compiler identifies each
  assumption for the consuming build's trust report.

### Shared reference models (RFC 0010)

- Define the logical model of a shared reference as the model of its
  referent when the reference was made. Reads with the matching capability
  expose that model through their checked contract. The model erases.

## 2026-12-03

### Code organization, packages, configuration and testing (RFC 0006)

- Adopt explicit modules and descendant privacy, with crate identities and
  module signatures for separate compilation.
- Add registry-free package identities, workspace manifests, crate dependency
  scopes, platform request composition and proof-aware public exposure.
- Select cfg before semantic checking and define checked built-ins, test
  discovery and process-isolated execution.
- The owner accepted the RFC on PR #57 for implementation on PR #72.
  Portable package and build-task protocols remain separate decisions.

### 128-bit runtime integers (RFC 0009)

- Add `i128` and `u128` with the existing fixed-width literal, arithmetic,
  bitwise, and proof rules.

### Explicit logical equations (RFC 0008, proposed)

- Generalize explicit body access to inherent and trait implementations sharing
  a canonical receiver constructor in the defining module or its descendants;
  free helpers use module ancestry without the receiver restriction.
- Make `unfold!(call)` a built-in expression returning an ordinary checked `===`
  proof for one instantiated body layer. Replace the proposed scoped opening
  statement; equation production alone has no comparison effect. Existing
  equality lemmas and `rewrite ... using` provide folding and substitution.
- Retain opaque defaults, separate source visibility, exact captures, checked
  dependencies and erasure. No new trust or general macro mechanism is added.
  The owner authorized implementation in #59 assuming #65 will be accepted.

## 2026-12-02

### Generic core decisions (RFC 0007)

- Reconcile PR #44 with G1-G11 and G7a: checked contracts, laws, logical
  members and defaults, development dictionaries and release specialization.
- Require exact trait/implementation source signatures; retain declared
  contracts on concrete calls. Remove the draft's contract-adapter policy.
- Specify declared Copy/Discard evidence, independent structural coherence
  ignoring logical indices, full associated identity and Rust-style qualifiers.
- Retain index equalities before erasure, one-pointer function addresses and
  validated intrinsic bindings. Add no new trust or runtime ownership tracking.
- Require finite generic instantiation and terminating combined bound/type
  normalization. G8 uses size-change analysis, admitting receiver descent
  with compensating growth elsewhere; unknown projection sizes require a
  justified bound or rejection. The draft's fixed-argument rejection is withdrawn.
- Const generics and derive generation remain later build follow-ups. New
  litmus is paper coverage; this design change does not implement generics.

- Correct the default-body example to require a static proof, and select
  each trait application in a separately bounded helper in the associated-output
  mismatch example. Their rejection outcomes and error codes are unchanged.

### Rust's spellings ([RFC 0004](design/rfcs/0004-rust-spellings.md))

- `interface` becomes `trait`; `import` becomes `use`, the C import
  included, with `import` and `export` reserved; a class is written in
  `#[derive(..)]`, and the compiler derives `Copy`, `Logical` and
  `!Discard`. The words are Rust's because the constructs are.
- Twenty-seven rule ids that carried the old words are renamed, among them
  `gen.interface` to `gen.trait`, `mod.import` to `mod.use` and
  `types.class.syntax` to `types.class.derive`. An RFC may rename ids
  until the first alpha.
- The specification, the standard library, the examples and the litmus
  programs are rewritten, and the parser reports each old spelling with
  the new one.
- An implementation of `Copy`, `Discard` or `Logical` is an error
  (P0223); a declaration has one derive list.

### Type, expression and numeric decisions (RFC 0005)

- Specify conditional aggregate, Boolean and runtime-address comparisons,
  with checked generated tuple implementations and no fixed arity cap.
- Require explicit struct fields and explicit discarding of non-unit
  statement results; preserve linear obligations and lexical pattern borrows.
- Specify one parent hold and complete checked restoration for multiple
  accessor places, including dependent invariants and nested holds.
- Use selected-target usize/isize widths consistently in snapshots, proofs,
  caches and concrete-width emitted code without merging source types.
- Align logical and runtime signed division with truncation toward zero;
  use separate Euclidean normalization for signed wrapping. Require proof
  excluding runtime MIN%-1, even for constant operands.
- Reject bare unsigned negation; omit saturating shifts; define count-based
  retained shifts, total zero counts, signed truncate, rotations and bytes.
- Preserve the existing cast/arithmetic baseline pending RFC 0003's separate
  assurance change. No new trusted rule or implementation is introduced.

## 2026-12-01

### Name binding ([design/name-binding.md](design/name-binding.md))

- Resolve type and value names separately with nearest-binding lookup
  and no retry after a type error. Modules share the type namespace;
  named-field struct construction uses it without reserving a value name.
- Make module/import collisions visibility-aware, while rejecting
  redundant imports even when they name identical declarations.
- Check every dependency of exposed signatures and contracts, including
  logical functions and visible fields. Ordinary methods are private by
  default; interface members inherit visibility without member modifiers.
- Restrict ordinary user-type implementations to the defining package
  without granting private-field access.
- Reject static patterns and missing constructor payloads. State scope
  for block declarations, locals, generic/value parameters and contracts,
  and require unique names within binding groups.
- Add direct declaration imports and per-entry aliases. Selective imports
  introduce only selected names and bind all visible target namespaces.
- Require declared package source names independent of checkout directory
  names. Manifest encoding and broader packaging work remain separate.

### Core semantics ([design/core-semantics.md](design/core-semantics.md))

- State ownership soundness for permission-free linear values. Opening a
  struct no longer permits plain or absent fields to hide an enclosing
  `!Discard` obligation; explicit destructuring consumes that obligation.
  Runtime moves still read without invalidating storage.
- Define permission-bearing construction through open fields and `pack`,
  defer dependent field compatibility to packing, and require every whole
  value to have all active components initialized.
- Permit an owned, unborrowed plain local to merge as unavailable after a
  conditional move. Previously every whole/moved-out mismatch was an error.
- Give core integer literals their resolved width and signedness, and
  require independent range validation after source type checking.
- Specify size zero and alignment one for empty runtime payloads.
  Replace address-only cell identity with erased origins and slots;
  retyping transfers authority between views and zero-sized regions get
  fresh origins through Create. No runtime identity machinery is added.
- Adopt the revised holds and scopes of `core-contents`, retaining old
  facts at old versions and semantic lifetime freshness on each entry.

### Foreign-entry checking and publication

- Preserve the existing nullable C pointer representation of `Option<Ptr<T>>`
  when narrowing the general C-layout guarantee to extern types.
- Limit `core.check.foreign` to function entry obligations. Previously it
  also required core validation of unused extern types, published aliases
  and export names; these publication checks belong to the backend.
- Reject elided `needs(..)` and `gives(..)` on defined extern functions.
  Previously the entry rule did not explicitly address contract elisions.

### What the core knows ([design/core-contents.md](design/core-contents.md))

- The core knows no lifetime, reference or lending. The lifetime rules are
  trusted declarations of `std::lifetime`, checked from their signatures.
  Before, the core chapter said nothing about lifetimes, while the model of
  the core had a lending statement, a reference type and reads and writes
  through references. (`core.syntax.none`, `life.rules`, `life.lend`)
- Aliases, accessor calls and `using` are holds: `hold x = M p` to
  `release x`, checked by the core along each path. `enter` calls a
  scope's `enter`, and the token it gives is pinned to the hold until it is
  passed to `exit`; a helper may borrow it and nothing else takes it by
  value. That each entry makes a new lifetime is the promise of the
  trusted rule *New*, not of the core's names. Before, an accessor call held its arguments to the end
  of the enclosing statement or alias block, the core left the overlap
  rules of an alias to elaboration, and there was no core rule for
  `using`. (`core.shape`, `core.check.hold`, `core.check.accessor`,
  `core.check.alias`, `core.check.release`, `core.check.hold.exit`,
  `core.check.accessor.pass`, `core.check.enter`, `core.check.enter.token`,
  `elab.hold`, `elab.accessor-extent`)
- A hold is not released while a hold made from it is in force.
  (`core.check.release`)
- `assert` has a checked body in `std` and no form in the core.
  (`ops.assert`, `core.syntax.none`)
- Function pointer types, the address of a function and a call through a
  pointer are in the core. Before, the core had none.
  (`core.syntax.types`, `core.syntax.places`, `core.check.fn-address`,
  `core.check.call-pointer`)
- Interfaces are declarations in the core, and a call through a bound is
  checked against the interface. Dictionaries and specialization are
  chosen after checking. Before, elaboration turned an interface into a
  struct of function values and a bound into a dictionary parameter.
  (`core.syntax.decls`, `core.check.interface`, `elab.table`, `elab.dict`)
- `[T]`, `str` and `char` are core types. Element and range places carry
  the proof that they are in bounds, and an element is never moved out; an
  element is assigned by `replace`. `&mut` of a part of a whole place
  updates the whole's content, and opens the struct only where a sibling
  field's type mentions the field the path goes through, at any level of
  the path; overlapping parts of one call need a proof that they are
  apart. Before, the core had only `p[o]` on arrays, no
  proof of bounds, and the rule that arguments do not overlap unless both
  are `&`. (`core.ctx.unsized`, `core.check.element`, `core.check.len`,
  `core.check.call.part`, `core.check.apart`, `values.element.move`,
  `elab.element`)
- Statics are place roots of the core and `static mut` storage has an
  address constant and trusted `acquire` and `release`. Before, the core
  had no statics. (`core.check.static`, `core.check.static-mut`,
  `core.dyn.static`)
- A function of `std` may be a trusted declaration; outside `std` only an
  imported C function states something unchecked. Before, the C import was
  said to be the only such place, though the memory primitives were
  already trusted. (`mod.std.trusted`, `trust.no-assume`)

## 2026-11-30

### Empty resource validity

- Every `Resource` implementation proves `valid(empty())` as a fifth law.
  The token invariant includes locations with no tokens. Previously the
  specification asserted that invariant without an empty-validity law,
  while the Lean model restricted it to locations with tokens. Empty
  ownership does not mean uninitialized storage. Model, compiler and
  example updates are tracked for the core section's implementation pass.
  (`perm.resource.empty`, `perm.invariant`)

### Proof-kernel implementation

- The reference compiler will implement its proof kernel independently in
  Rust and compare it with Lean's kernel on the same terms, claimed types
  and logical environment. Before, the compiler record left the kernel
  implementation open. This settles the architecture for M5; it changes
  no language rule and adds no trusted axiom. Implementation and
  comparison are still to come.

### Operator precedence

- Operators bind and group as a table in chapter 6 says: Rust's order,
  with `===` and `!==` among the comparisons, and `==>`, grouping to the
  right, and `<==>` below `||`. Comparisons do not chain, and neither do
  ranges. Before, the specification gave no precedence; the parser's
  table was the only statement of it. (`ops.precedence`,
  `ops.precedence.chain`)

### Conservative defined extern functions

- Every defined `extern fn`, including private callbacks, now has a
  conservative interface: no generic or logical inputs, no nonempty
  `needs`, no borrowing modes or resource transfers, and only admitted
  C value types. Pure `gives` propositions and logical reasoning inside
  the body remain allowed. Before, foreign callers were bound by erased
  contracts only by convention. (`trust.abi`, `trust.abi.definition`,
  `trust.abi.values`, `trust.abi.callback`)
- Only unrestricted `pub extern fn` publishes a foreign name;
  `pub(mod)` and `pub(pkg)` do not. Export headers expose the layouts of
  the value types they mention; `pub struct` alone is source visibility.
  (`trust.abi.export`)
- No runtime validation is synthesized. The programmer writes explicit
  boundary functions. Core checking retains and validates the entry
  classification before erasure. (`trust.abi.checks`, `core.check.foreign`)

- `extern` can annotate any type declaration; unsupported representations
  are rejected. Defined extern interfaces require recursively qualified
  extern types. `pub extern` types publish standalone header declarations;
  aliases publish typedefs. Before, there was no explicit type opt-in.
  (`trust.abi.type`, `trust.abi.type.export`)
- Ordinary user-defined types and functions no longer promise a C ABI.
  Previously all structs, unions and arrays promised C layout and layout
  queries were described entirely by C's rules. Extern representations
  retain their C guarantee. (`types.struct`, `types.array`, `mem.layout`,
  `trust.layout`)

### Literals, bits and locals, as Rust has them

- A number without a suffix that nothing in its function fixes is an
  `i32`, or an `f64` if it is a float. Before, the type of an unsuffixed
  number was not said. (`types.primitive`)
- `&`, `|` and `^` are defined on `bool`, evaluating both operands. Before,
  they were defined on integers only. (`ops.int.bits`)
- A shift amount is a `u32`, whatever the type shifted. Before, its type
  was not said. Rust takes any integer type; the methods `checked_shl`,
  `wrapping_shl` and their like take a `u32`, and so does the operator
  here. (`ops.int.bits`)
- `let x;` declares a local with no value, assigned before it is read and
  once unless `mut`. Before, the form was not in the specification, though
  a litmus program used it. (`values.local`)

### The standard library

- The standard library is the package `std`, and the prelude is a table of
  its names. Before, `mod.prelude` said a fixed set of names needed no
  import and did not say which. The memory primitives, the equality lemmas
  and the lifetime library are not in it. (`mod.prelude`, `mod.std`)
- The primitive types, `Ptr`, `size_of`, `align_of`, the classes and the
  logic's own types are declared by rule in modules of `std`, and only `std::prim` gives a primitive type
  methods of its own. Before, nothing declared them, and an `impl` block
  with no interface could be written for any type in any module.
  (`mod.std.builtin`)
- A function of `std` may have its body still to be written, as `{ .. }`;
  a program that reaches one cannot be built. (`mod.std.pending`)

## 2026-11-29

### Modules

- A new chapter: a module is a directory, a package a tree of modules, and
  there are four visibilities with the file as the default. Before, "a
  module is one file" and fields were private to it, with no more said.
  (chapter 16)
- An item depends only on the declarations of what it uses; a package has
  a signature made from declarations alone. `transparent` logic fns are
  removed. (`mod.check`, `mod.declaration.complete`, `mod.signature`,
  `logic.fn.opaque`)
- The C backend is the reference implementation's, not the language's.
  Import blocks are complete in themselves and checked against the header;
  exports produce a header. (`compile.c`, `trust.import.check`,
  `trust.import.struct`, `trust.abi.export`)
- Imports and the rule for which methods need one. (`mod.import`,
  `mod.method.own`, `mod.method.outside`)

### Integers, bits and bytes

- Arithmetic that does not abort, bit operators and methods, the
  non-aborting conversions, byte-array conversions of integers, and
  float-to-bits conversions. Before, only checked arithmetic and proved
  shifts were specified. (`ops.int.variants`, `ops.int.bits`,
  `ops.int.convert`, `ops.int.bytes`, `ops.float.bits`)

### Corrections after review

- Every type has a model: its structural model unless it implements
  `Model`. Before, a type had a model only if it declared one, and a
  generic container's contracts were ill-formed for an element type without
  one. `#[derive(Model)]` now only states the default.
  (`types.logical.model.structural`, `logic.capture`, `gen.derive.model`)
- A mutable accessor states what the yielded place first holds, and that
  fact is usable when the place is received. Before, `at_mut`, `cell_mut`
  and `range_at_mut` stated only the final value, so a caller could not
  prove what `v[0] += 1` does. (`fn.accessor.yield`, `mem.trusted`)

- A closure written without `move` cannot consume a capture. Before, it
  could capture a value by move, and a function that called it twice ran
  the consuming body twice. (`fn.closure.no-consume`)
- A borrowed shape is used through projections into the original place, and
  there is no mutable shape. Before, a shape by `&` or `&mut` was said to
  be an accessor over the same memory, which the layouts do not allow.
  (`gen.derive.shape.borrowed`, `gen.derive.shape.no-mut`)
- `find` says that the character occurs at the position returned and
  nowhere earlier, and that `None` means nowhere. `decode_at` relates the
  character to the bytes. Before, both contracts admitted wrong results.
  (`text.search`, `text.decode`)

### Statics

- `static` declares an immutable global with an address, and `static mut`
  storage guarded by the memory permission, obtained with `acquire` and
  returned with `release`. Before, there was no global state.
  (`static.item`, `static.mut`)

### Function pointers

- `fn(..) -> R` is a type: the address of a function, with no contract.
  (`fn.pointer`)
- A C-ABI function is declared `extern fn`, and `extern fn(..) -> R` is the
  type of its address. Before, a function "may be exported" with no syntax.
  (`trust.abi`, `fn.pointer.extern`)

### Lifetimes

- The rule Shorten is removed. It took a proof that one lifetime outlives
  another, and no rule produced one. Several places are lent under one
  lifetime instead. (`life.one-lifetime`, `life.lend.several`)

### Iteration

- `for` runs over any `Iterator`, or over a `Consume` type by its
  `into_iter`. `for x in &p` and `for x in &mut p` lend `p` for the loop.
  Before, `for` was defined for integer ranges only. (`ops.for.iter`,
  `ops.for.consume`, `ops.for.lend`, `gen.std.iter`)
- `.` looks through `Deref`. Before, there was no automatic dereference.
  (`ops.deref.dot`)
- A method's receiver may have a type that dereferences to `Self`.
  (`fn.method.receiver`)
- The permission a method needs is an associated type of its interface, and
  a `move` closure's is read off its body. Before, it was a type parameter,
  `Iterator<P = ()>`. (`gen.interface.perm`, `fn.closure.move.needs`)
- Permission types form tuples. (`perm.tuple`, `perm.lookup.normalize`)
- An interface method may have a default body. (`gen.interface.default`)

### Scopes

- `using name = e;` and `using name = e { .. }` enter a `Scope` and leave
  it on every way out of the block. (`ops.using`)
- An associated type may take logical parameters. Before, it took none.
  (`gen.assoc`)
- The lifetime library gains `Lend` and `LendMut`, and a twelfth trusted
  rule, so a lifetime can be opened over ordinary code as well as over a
  closure. (`life.lend`)

### Owning closures

- `move |x| body` is a closure that owns its captures, is a value, and
  implements a one-method interface. Before, every closure was second-class
  and none could be stored. (`fn.closure.move`)

### Text

- A new chapter: `str`, `char`, boundaries and slicing, literals, the
  `Static` fact, and formatting with `f".."` literals and `debug`.
  (chapter 15)
- A function may pass on a closure it was given. (`fn.closure.forward`)
- A constant or a literal may be the root of an accessor's result.
  (`fn.accessor.origin`)

### Models, equality and derivation

- Naming a runtime place in logical code means its model, with no fallback
  to the snapshot. Before, a type with no model was read as its snapshot.
  (`logic.capture`, `types.logical.model`)
- Snapshot types are closed, and the functions of bounded integers are
  listed. (`types.logical.snapshot.closed`, `types.logical.snapshot.int`)
- `==` in logical code is the type's equivalence, distinct from `===`.
  (`logic.eq.equiv`, `gen.std.logical`)
- The standard interfaces state contracts against the model's relations.
  Before, each paired a logic member with a runtime member on the runtime
  type. (`gen.std`)
- Derivation is by structural representation, with `#[derive]` and
  `#[model(derive(..))]`. (`gen.derive`)
- An interface may build on others and bound their associated types, and a
  bound may name several interfaces. (`gen.interface.super`,
  `gen.interface.assoc-bound`)

### Constants

- `const` items. (`const.item`)

### Third review corrections

- A stored value's permissions have a home: the initialized cell. Before,
  the core named two homes, the logical context and a whole place, and
  could not say where a vector's buffer token is once the vector is moved
  into the heap. (`core.ctx.own`, `core.ctx.own.cell`, `mem.cell.owns`)
- A match on a proof produces a proof, and a witness does not leave it as
  a value. Before, matching bound a witness as a logical value, so two
  proofs of one proposition built from different witnesses could be told
  apart, which proves a falsehood. A witness needed as a value is a
  logical result. Choice is a library function. (`logic.prop.match.proof`,
  `logic.prop.witness`, `logic.choice`)
- A `prop` arm is written `Arm(witnesses) => { condition }`, and a proof is
  built with `Name::Arm(witnesses) @ proof`. (`logic.prop.decl`,
  `logic.prop.build`)
- An alias fixes the indices of its place at the binding. (`values.alias`,
  `core.check.alias`)
- Returning a `&mut` alias from an accessor passes the access to the
  caller instead of ending it. (`core.check.accessor.pass`)
- The memory permissions and primitives accept element types that are not
  `Discard`. Before, `take`, `init` and `move_range` had unmarked
  parameters, so a vector of linear elements could not be justified.
  (`mem.class.param`)
- `Raw` is declared `!Discard`.
- A destructor is checked as taking `self` by value, so it may leave
  fields moved out. Before, the core's return rule for `&mut` parameters
  rejected what the surface allows. (`core.check.drop-def`)

### Naming a place

- `let x = &p;` and `let x = &mut p;` bind an alias of a place that lasts
  to the end of the enclosing block. Before, a place could be used only in
  the expression that wrote it, so an accessor's result could not be named
  and nothing could be proved about it after the call. (`values.alias`,
  `core.check.alias`)
- `Option::get` in the arena example has its natural contract again.

### Equality and the arena proofs

- Equalities are used through four library lemmas, and a `match` on a
  logical variable refines the goal and the facts in scope. Before, the
  specification gave no way to use a proved equality. (`logic.eq.use`,
  `logic.match.refine`)
- `rewrite t => u;` makes the checker compare modulo an equality or an
  equivalence to the end of the block; its proof follows `using`.
  `prove(P)` is an expression, and `by` after it gives the proof or names
  a procedure. (`logic.prove`, `logic.rewrite`)
- The arena has a model, a map from live keys to values, and `insert`,
  `get` and `remove` state their results against it. Its proofs are
  written out except associativity of the resource.
  (`examples/arena.prvb`)
- `drop` in the core is defined for `Discard` types only, and a type
  parameter is never plain. (`core.ctx.drop`)
- The `aligned_alloc` declaration is the C17 one; a C17 library is
  required. (`mem.alloc.sys`)

### Discard

- The `linear` keyword is replaced by a class. `Discard` is held by every
  type unless it is declared `!Discard`. (`types.class.discard`)
- Linearity is no longer inferred from fields: a type with a linear field
  declares `!Discard` or implements `Drop`. (`types.class.discard.fields`)
- A type parameter is `Discard` unless marked `?Discard`. Before, nothing
  said whether generic code could drop a value of a type parameter, and the
  vector's `deinit` discarded elements of any type. `deinit` now requires
  an empty vector, and `clear` exists only for `Discard` elements.
  (`types.param.discard`, `mem.containers`)

- The memory permissions are `!Discard` for every element type. Before,
  `PointsTo` and `Range` were linear unless the element type was `Copy`.
  `vacate` is the explicit step for cells of `Copy` values. (`mem.class`,
  `mem.vacate`)

### Second review corrections

- The core says where a permission is: in the logical context or in a whole
  place. `take` and `put` move one between the two, and `unpack` and `pack`
  divide and gather a struct's holdings. Before, an opened field's content
  was a projection of a snapshot, which grants nothing, so the core could
  not account for a function using a token stored in a struct.
  (`core.ctx.own`, `core.check.take`, `core.check.put`, `core.ghost.homes`)
- The `needs` arguments of a call are no longer all sent to the kernel:
  proofs are, permissions are checked as in a step. (`core.check.call`)
- `Held<T>` of a declared-linear type is linear even when it holds nothing.
  Before, `held(ticket)` could discard a linear value with no permission in
  it. (`types.logical.held`)
- `aligned_alloc` is imported with C's own result, a nullable pointer, and
  its permissions are indexed by that result. `Raw` is built in Proverb.
  Before, the import returned a three-field struct that C does not return.
  (`mem.alloc.sys`, `mem.model`)
- The arena's resource has one representation for every combination, so the
  unit law holds. Before, joining the authoritative part with the empty
  piece gave a different constructor. (`examples/arena.prvb`)
- Validate-two is a sixth trusted token rule, for two borrowed tokens whose
  values differ. Before, the arena's helper joined two borrowed tokens,
  which is unsound if both borrows are of one token.
  (`perm.rules.validate-two.borrowed`)
- The arena's free list has a no-duplicates invariant. Without it `insert`
  could not prove that the index it took is no longer free.

### Capture

- Capture by model is confirmed as the rule. The alternative, capture by
  snapshot with explicit views, was set aside: a contract such as `Clone`'s
  must hold across values whose representations differ.

### Allocators

- **The block token names its allocator.** `Block(a, n)` became
  `Block(by, a, n)`, a library permission over an authoritative map held by
  the allocator. This replaces the earlier patch that made `free` refuse an
  empty block: authority to free is now an entry in one allocator's map.
  (`mem.alloc.*`)
- **Memory has a byte-level view.** Addresses count bytes, `size_of` and
  `align_of` are constants, and two trusted steps convert between
  uninitialized bytes and uninitialized cells. (`mem.layout`, `mem.retype`)
- **Allocation goes through an `Allocator<by>` interface.** The typed
  primitives `alloc`, `alloc_array`, `free` and `free_array` are gone; the
  trusted base is C's `aligned_alloc` and `free`. (`mem.alloc.interface`,
  `mem.alloc.sys`)
- **Containers take their allocator per call and are linear.** The vector
  example is now `VecIn<a, T>`. (`mem.containers`)
- **Everyday containers are wrappers.** `Vec<T>` wraps `VecIn<SYS, T>`,
  takes no allocator, aborts on failure and implements `Drop`.
  (`mem.containers.sys`)
- **A structure in an arena can be released without a walk.** `Held<T>` is
  the permissions a value holds, `held(x)` obtains it, the trusted step
  `abandon` gives up a cell's value without reading it, and a type opts in
  by implementing `Dissolve`. (`types.logical.held`, `mem.abandon`,
  `mem.containers.release`)
- **Interfaces may take a logical parameter.** (`gen.interface.logical`)
- `UninitCells<T>(a, s)` describes a set of cells that is not an interval.

### Corrections after an external review of the first draft

- **Terms and resource steps are distinct.** The five token rules were
  described as logic functions, and logic functions as pure. A pure
  `create(v)` would denote the same location on every call. A logic fn with
  a permission in its signature is now a resource step: an erased action,
  not a term, whose logical results are fresh names. The core has a `step`
  statement and a checking rule for it, beside the kernel's judgement for
  terms. (`logic.fn.kinds`, `perm.rules`, `core.check.step`)
- **A snapshot describes a permission and does not contain it.** Nothing
  said so, and `snap(v).init` could be read as a second, spendable token.
  (`types.logical.snapshot.perm`, `logic.capture.perm`)
- **Witnesses are logical results.** The rule that a witness is obtained by
  matching on a proof is not available in the logic: a witness inside an
  existential can only be used to prove another proposition. A witness the
  caller needs as a value is returned as a logical result with its proof in
  `gives`. (`fn.contract.only`, `fn.result.logical`)
- **An empty block is not authority to free.** `Block(a, 0)` could be made
  at any address and satisfied `free`'s contract with `n = 0`, so a copy of
  a live allocation's base pointer was enough to free it. `free` now needs
  `n > 0`, and an empty block is discarded, not freed.
  (`mem.block.authority`, `mem.trusted`, `mem.free-array`)
- **An accessor's result must come from its caller.** No rule rejected an
  accessor that returned one of its own locals. (`fn.accessor.origin`,
  `core.check.accessor-def`)
- **The negated loop condition is known only on the condition-false exit.**
  "After a loop, the negation of its condition is known" made
  `while true { break; }` prove `False`. In the core a loop now has an exit
  signature and `break` passes arguments to it. (`logic.facts.loop-exit`,
  `core.check.loop`)
- **By-value parameters are owned locals, and "plain" respects `linear` and
  `Drop`.** The core's return rule exempted parameters, and its definition
  of plain admitted a linear struct of plain fields, so the core could not
  reject a function that drops a linear parameter. (`core.ctx.content`,
  `core.check.return`)
- **`Clone` preserves the model, not the snapshot.** A deep clone has a
  different buffer address. (`gen.std`)
- **Every imported C function is trusted.** The rule that a function with no
  contract is safe to call when its parameters need no permission was
  wrong: a function with no pointer parameters can free storage an earlier
  call handed out. A declaration now also asserts a frame, and library
  state is modelled with a permission. (`trust.import.all-trusted`,
  `trust.import.state`)
- **The arena example is complete.** It now states the authoritative-set
  algebra, with exclusive fragments, and defines `insert` and `remove`.

### Earlier the same day

- The source file extension is `.prvb`.
- The language is named Proverb.
- The borrow modes are spelled `&` and `&mut`, in Rust's positions. They
  were `ref` and `mut` written before the parameter name.
- The contract blocks are named `needs` and `gives`.
- The core calculus and the elaboration into it were added (chapters 13
  and 14).
- First draft of chapters 1 to 12, the examples and the litmus corpus.

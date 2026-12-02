# Choices type checking made where the specification is silent

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's T1-T21 decisions, including T12a/T12b, completed on 2026-12-02; specification and implementation reconciliation remain open
- **Rules:** `gen.std`, `gen.impl.conditional`, `gen.impl.no-blanket`, `gen.derive.checked`, `gen.compile`, `mem.model`, `mem.cell.identity`, `logic.eq`, `logic.eq.equiv`, `mod.vis.default`, `values.place`, `fn.result.logical`, `types.class.discard`, `values.drop`, `fn.accessor.one`, `values.alias.tuple`, `values.match.assign`, `values.match.modes`, `types.param.logical`, `values.modes.operators`, `types.primitive`, `types.literal.range`, `core.syntax.types`, `ops.int.convert`, `gen.trait.contract`, `ops.int.variants`, `logic.ops.total`, `ops.split`, `ops.int.bits`, `ops.int.bit-methods`

## Question

Type checking checks the runtime code of each body. Where the
specification does not say, it chose.
[compiler/crates/types/TYPES.md](../compiler/crates/types/TYPES.md) lists
the original checker conventions. All nine choices are now settled by
this record, N4 or existing rules. The compiler documentation and pipeline
remain to be reconciled; closing this decision issue does not certify them.
The initial questions included:

1. **What `==` and `<` are defined on.** Equality: the primitive types,
   `Ptr`, tuples, `Option` and `Result` whose parts have it, and a type of
   the program that implements `PartialEq` or `Eq`. Ordering: numbers,
   `char`, tuples whose parts have it, and a type that implements
   `PartialOrd` or `Ord`. `gen.std` says `a == b` calls `PartialEq::eq`;
   until the library declares which standard types implement it, this is
   the recorded checker convention. T1 and T2 settle aggregate equality
   and ordering, T3 settles Boolean ordering, and T4-T5 settle pointer
   equality and ordering. The remaining original choices are accounted for
   in the completion table below.
2. **How visible a method is with no keyword.** As any declaration: its
   file alone (`mod.vis.default`). Name resolution left this open (its
   choice 9, in [resolution-choices](resolution-choices.md)).
3. **A call as a place.** A call is a place when the function returns by
   `&` or `&mut`, so `first_mut(&mut v) = 7` is accepted and `get() = 3`
   is not. The current `fn.accessor` and `values.place` rules already
   specify this distinction; the checker exemptions for unknown calls
   and method calls are implementation follow-up, not an accepted
   extension of what counts as a place.

## Options

For each: confirm the choice, or say otherwise and the checker changes
with a test that fails today.

## Accepted method visibility

Choice 2 is settled by N4 in
[resolution-choices](resolution-choices.md): ordinary methods default to
file-private visibility; trait members and their implementations
inherit the trait's visibility without independent modifiers. This
includes default/logical methods and associated types. The implementation
and tests were deferred to completion of the name-binding section. This
settles method visibility independently of the decisions below.

## Accepted decisions

### T1: conditional equality for standard aggregates

Tuples, arrays, slices, `Option` and `Result` provide `PartialEq` when all
their component types provide it, and `Eq` when all their component types
provide it. This is a type-level condition, including for an empty value
or a variant that carries no payload. Comparisons use the existing
same-type trait (`other: &Self`); no cross-type `PartialEq<Rhs>` is
introduced.

- Tuples and arrays compare corresponding elements. Slices compare their
  lengths and corresponding elements, independently of storage identity.
- `Option` and `Result` compare their variants and, for matching variants,
  their payloads. Different variants are unequal.
- Comparisons use component equality, not raw memory equality. Padding
  and storage representation do not define equality.
- Floating-point components retain `PartialEq` without `Eq`; aggregation
  does not add reflexivity. User-defined types still require an explicit
  implementation or derive, with the existing checks against their models.

Use ordinary conditional library implementations for `Option`, `Result`,
arrays and slices. These implement a trait for a specific type family,
as `gen.impl.conditional` already permits; the restriction on general
blanket implementations such as `impl<T: A> B for T` remains unchanged.

For tuples, the compiler generates checked implementations for the tuple
arity used, without a fixed library arity cap or a new variadic-generics
feature. Generated bodies, contracts and proof terms are checked through
the ordinary pipeline. Generation is not a trusted equality shortcut;
implementations must agree with the aggregate's logical model and the
applicable relation laws. The exact implementation is deferred with the
rest of this section.

These implementations follow the existing generic compilation policy:
dictionary passing in development builds and specialization in release
builds. This decision adds no separate dispatch mechanism and makes no
new guarantee that development builds have zero dispatch cost.

Ordering, pointer comparison semantics and comparison availability outside
these standard aggregates are not decided by T1.

### T2: lexicographic and variant ordering for standard aggregates

Tuples, arrays, slices, `Option` and `Result` provide conditional ordering
implementations under their component types' applicable `PartialOrd` and
`Ord` bounds. Comparisons use the same-type trait. Partial ordering
does not become total merely by placing a value in an aggregate.

- Tuples and arrays compare corresponding elements from left to right.
  Continue only when a component comparison reports equality; the first
  less, greater or unordered result decides the aggregate comparison.
  All equal components give equality.
- Slices use the same comparison of their common prefix. If that entire
  prefix is equal, the shorter slice is less; equal lengths give equality.
- `Option` has the fixed order `None < Some(_)`. Two `None` values compare
  equal; two `Some` values compare their payloads.
- `Result` has the fixed order `Ok(_) < Err(_)`. Matching variants compare
  their payloads. These variant precedences are standard-library contracts,
  independent of the declarations' current textual variant order.
- An unordered component comparison that the algorithm reaches makes the
  aggregate comparison unordered. Components after an earlier decisive
  result are not compared. For example, a NaN in an unexamined later
  component does not invalidate an order established by an earlier one.

For example, `(1u32, 100u32)` is less than `(2u32, 0u32)`; a slice with
elements `[1, 2]` is less than one with elements `[1, 2, 0]`. The former
uses lexicographic ordering, not the componentwise partial order.

Use ordinary conditional library implementations for `Option`, `Result`,
arrays and slices, and checked generated implementations for tuples, as
in T1. Their contracts must agree with the corresponding logical model
relations, with the required laws checked. No general blanket
implementation, specialization override or new trust is introduced.

Primitive and pointer comparison choices, cross-type comparisons, and a
general rule for the ordering of user-defined enums are outside T2.

### T3: total ordering for Boolean values

`bool` provides `PartialOrd` and `Ord` with `false < true`, consistently
with its equality. Equal Boolean values compare equal, and comparing two
Boolean values never produces an unordered result. The standard
implementations and their contracts use that same order on the logical
`Bool` model.

This allows Boolean sorting keys and their use in the conditional
aggregate implementations accepted in T2. For example,
`(false, 100u32) < (true, 0u32)` is true; sorting by `(is_archived, id)`
places non-archived records first and then orders each group by `id`.
The source checker's current rejection of Boolean ordering is to be
reconciled after this section's decisions are complete.

### T4: runtime pointer equality and logical cell identity

`Ptr<T>` provides `PartialEq` and `Eq` by comparing runtime addresses for
pointers of the same type. Comparison does not read the pointees and needs
no permission to access their contents. It requires no equality bound on
`T`. This includes pointers to values whose types have no equality
implementation.

A pointer copy compares equal to its source. Distinct logical cells,
including adjacent zero-sized cells, may also have equal runtime addresses
and compare equal. The result establishes address equivalence only: it
does not establish equality of the full logical pointer values, an
allocation's identity, or permission to exchange or access their cells.
In particular, runtime `==` does not supply logical sameness (`===`) for
substitution of cell identities or permissions.

The logical relation used by the equality contract must express observable
address equivalence while retaining the pointer model's distinct cell
identity. Reconciliation must account for the memory model's block/offset
addresses, zero-sized cells and allocation reuse: an old and a new cell
cannot acquire the same logical identity merely because their runtime
addresses coincide. This is a model/backend obligation, not a claim that
the current model already expresses native address reuse.

Cell identities remain erased. The decision adds no runtime identity words
or tracking and no new authority to access memory. The alternative of
requiring a named address-comparison operation instead of providing pointer
equality traits was not chosen. Pointer ordering and cross-type
comparisons are separate decisions.

### T5: runtime pointer ordering

`Ptr<T>` provides `PartialOrd` and `Ord` over runtime addresses, including
pointers from unrelated allocations. No pointee ordering bound or
permission to read the pointee is required. The traits use the same
pointer type on both sides and allow generic sorting and address-keyed
ordered collections. This replaces the checker's current convention of
rejecting pointer ordering; implementation is deferred.

A pointer at runtime address `0x1000` compares less than one at
`0x2000`, regardless of allocation identity. Equal addresses compare equal,
consistently with T4, including distinct zero-sized cells. The order is an
address order for that execution, not allocation order, logical slot order
or an order promised to persist across runs. Comparison supplies no
same-allocation, bounds or access proof and introduces no source-level
pointer/integer casts or runtime identity tracking.

The model and backends must give the same comparison meaning. In
particular, the C backend cannot implement unrestricted pointer ordering
by emitting C relational comparisons between unrelated allocations; it
needs a defined target address-comparison lowering. The obligation belongs
with T4's address-model reconciliation. Retaining equality without ordering
was considered and not chosen. This does not extend comparison to function
pointers or introduce cross-type pointer comparisons.

### T6: explicit fields in struct literals

Every field must be explicitly supplied in a struct literal: runtime data,
logical data, proofs and permissions. Existing field shorthand still
explicitly supplies the named field. A proof field may contain an explicit
proof or `_`, which creates an ordinary checked proof obligation; the hole
does not assume the proposition. Erasure does not justify omitting a field.

For `struct Small { n: u32, small: @(n < 100) }`, `Small { n: 7 }` is
rejected for the missing `small` field, even though the proposition is easy
to prove. Write `Small { n: 7, small: _ }` and discharge the obligation.
`Small { n: 200, small: _ }` cannot be accepted without a checked proof of
its required proposition.

Logical witnesses must be explicitly supplied. Permission fields receive
real owned permissions under the ordinary transfer rules, with no
duplication or creation from erasure. Construction remains subject to the
existing visibility rules. This decision does not change permission lookup
at function calls or the erasure of logical fields from runtime layout.

The owner chose A over automatically generating obligations for omitted
proof fields. Explicit construction makes every field visible and avoids
an omission rule specific to proofs. This follows the language's design
priorities in [AGENTS.md](../AGENTS.md): Proverb is for AI agents, extra
boilerplate is acceptable, and runtime speed, compilation speed and strong
guarantees from signatures matter. Explicit `_` still invokes proof
discharge; this decision makes no claim of a measured compilation speedup.
Reconciliation of the checker and the rest of the pipeline is deferred.

### T7: explicit discarding of statement results

A non-tail block-form expression without a trailing `;` must produce unit
on every path that completes normally. With `;`, its expression may
produce a value, but that result may be discarded only under the ordinary
`Discard` and drop rules. This applies to block and control-flow
expressions used as statements, rather than as a binding initializer,
argument or other value-producing expression.

For example, `if flag { 10u32 } else { 20u32 }` followed by `work();` is
rejected: the intermediate `if` produces a number without explicitly
discarding it. Write `if flag { 10u32 } else { 20u32 };` to discard the
number. A final expression without `;` still supplies the block's result,
as in `fn answer() -> u32 { 42 }`. Divergence does not need to manufacture
a unit value.

A semicolon cannot make `make_token();` legal when the returned token is
`!Discard`: it must be consumed through an allowed operation. This
decision does not change cleanup ordering or introduce a new discard
operation. The statement-typing distinction requires no runtime tracking;
ordinary destructor effects still apply.

The owner chose A over automatically discarding non-unit results from
intermediate block-form expressions without `;`. The current type checker
already distinguishes these cases, while choice 9 in TYPES.md describes
them too loosely. Reconcile that description, the specification and the
complete pipeline after the section's decisions are finished.

### T8: multiple places from an accessor and tuple alias patterns

An accessor may return a tuple of places, and a tuple pattern may name
those places as aliases. This accepts `fn.accessor.one` and
`values.alias.tuple`, subject to the checked restoration discipline below.
Each result is a place with the mode in the signature; pattern bindings
name those places rather than move their contents. Check every result
against the existing origin, access and exclusivity rules, including
disjointness wherever exclusive results coexist.

For example,
`fn split_at_mut(&mut self, mid: usize) -> (&mut [T], &mut [T])`.
Its caller writes
`let (left, right) = &mut values.split_at_mut(mid);`
and can pass the aliases together as `process_both(&mut left, &mut right)`.
The split's bounds obligation must be met, and its implementation must
establish the required disjointness of the yielded places.

The owner chose A over restricting accessors to one result. This expresses
a split directly and exposes access guarantees in its signature, with the
cost of tracking multiple returned places and their restoration. A
single-result restriction would require separate accessors where borrowing
permits, callbacks or library reference wrappers for these API shapes.

These are still second-class places, not first-class reference
values that can be put in a collection or arbitrary field. The original
root remains subject to the existing access restrictions while the aliases
are in use. Tuple notation requires neither a heap allocation nor runtime
borrow tracking; the backend may represent yielded places directly. This
does not promise a particular calling convention or eliminate ordinary
address calculations. It introduces no early-release policy, new lifetime
inference or change to cleanup ordering. Mixed owned-value/place result
forms are outside this decision.

#### Checked restoration

The owner asked whether this can be robust and how the two places join
back into one. The accepted refinement is one parent hold for an
accessor invocation, governing all its yielded places and preserving the
connection to its borrowed arguments. Naming two results does not create
two independent authorities that can each restore the parent.

For `split_at_mut`, the original slice and its storage remain in place.
The views name fixed subranges `[0, mid)` and `[mid, len)`. Writes through
them change that storage directly. Rejoining ends the restricted access
and restores authority to use the original slice; it does not concatenate
or copy runtime buffers. The original bounds and origin are retained, not
reconstructed by guessing from two pointers. Equal physical addresses,
including for zero-sized elements, do not establish logical identity or
authority to join unrelated views.

At the end of the alias block, or an earlier exit that ends the access:

- All holds derived from either result must have ended first.
- Every exclusive result must be whole, with its owned permissions and
  dependent fields accounted for. A value moved out through an alias must
  have been replaced where the existing rules require that.
- The checked restoration must account for all yielded parts and any
  retained remainder, preserve origins and fixed extents, and re-establish
  each borrowed parent's required type and invariants from the final
  contents. Restoring one result alone cannot unlock a shared parent.
- Only then does the parent hold end, making the original arguments
  available and establishing the accessor's checked `final` facts. Facts
  about old contents remain about those old contents.

Nested splits compose by restoring the inner views before their parent
view can be restored. This follows the existing lexical alias extents and
dependent-hold release order; it adds no inferred early release.

The definition of the accessor must justify restoration for the mutations
its result types and modes permit. Disjoint fields of an invariant-bearing
struct are not automatically independently mutable: two unrestricted
`&mut` results cannot silently authorize breaking a relation required by
the parent. Such an accessor must preserve the invariant through its
exposed types and checked contract, or it must be rejected. No hidden
caller obligation or reuse of a stale proof may justify restoration.

For a slice split, the contract can relate the final parent sequence to
the two final subsequences while preserving their extents. The caller uses
that checked signature rather than rechecking the accessor body. Parent
holds, restoration evidence and permission joins are static; this decision
requires no runtime borrow counters or buffer-copying join operation.

This is an accepted verification obligation, not an implementation claim.
The current core hold representation has one yielded name and result mode,
and both Rust and Lean core checkers explicitly reject accessor definitions
with bodies as outside their model. General accessor-body verification and
the multiple-result restoration rule must be modelled and checked during
reconciliation. Coverage must reject overlapping outputs, premature parent
release, missing restoration, escaped nested holds and stale dependent
proofs, and accept nested splits restored in the proper order.

### T9: replacing a matched place in an arm with no bindings

An arm of `match &mut place` may assign the whole matched place when its
pattern binds no names, subject to ordinary assignment, ownership and
exclusivity checks. This confirms `values.match.assign`. Whole-place
assignment remains forbidden while an arm's pattern bindings borrow it.

For `enum Slot { Empty, Full(u32) }`, consider an arm
`Slot::Empty => { slot = Slot::Full(7); }` in `match &mut slot`.
That arm has no alias into the old value. A pattern `Slot::Full(_)`
also binds no name. By contrast, `Slot::Full(value)` in that match binds
an exclusive alias of the payload, which lasts for the arm under
`values.match.modes`. Replacing `slot` while that alias exists would
invalidate the place it names.

The owner chose A over forbidding whole-place assignment throughout every
`match &mut`. This supports direct state transitions with a local check on
the pattern, instead of requiring inspection and assignment in separate
control-flow constructs.

This decision retains lexical pattern-borrow extents. It does not
allow replacement merely because a bound name is unused, or infer the
last use of that name. `_` introduces no binding; a named binding still
does, including a binding of the whole matched value. An independent hold
or another conflicting access can still prohibit assignment.

Ordinary assignment must dispose of the old value lawfully: no arm may
overwrite a value whose type is `!Discard` merely because its pattern
binds nothing or its current variant has no payload. The existing rules
for dependent fields and stale proofs continue to apply. A variant fact
learned by matching describes the old content; assigning a new variant
does not make that fact true of the new content. This decision adds no
runtime borrow state and does not change by-value match consumption.

### T10: user-defined opaque logical types as generic indices

A runtime struct, enum or union may have a logical parameter whose type is
a user-defined logical struct made opaque by privacy. Eligibility is not
restricted to built-in opaque logical types. This confirms
`types.param.logical`, subject to the existing opacity and visibility
rules and the restriction that a logical type argument is a variable or
named constant, not an arbitrary expression.

For example, a library exposes an opaque logical `GraphId`. A client can
declare `struct NodeId<g: GraphId> { index: u32 }` and a function signature
can require a node from the graph identified by `g`. The parameter is
logical and erased; `NodeId<g>` need not store `g` at runtime. This can
also describe identities for arenas or sessions without introducing a
compiler-known identity type for each library.

The owner chose A over restricting eligibility to built-in opaque types.
Libraries can express these guarantees in signatures using the general
logical-parameter mechanism. The checker must validate opacity and logical
classification, rather than use a fixed list of eligible built-ins.

This decision does not introduce arbitrary dependent expressions into
runtime type equality, arithmetic normalization or proof search for
matching type arguments. Opaque logical indices remain erased. It also
does not create identities or establish freshness: a new name for a value
does not make a new identity, and identity creation still requires the
appropriate checked or already-trusted protocol. The accepted C16a
origin-creation mechanism is unchanged. Reconciliation is deferred with
the rest of the section.

### T11: arithmetic operand modes

Runtime arithmetic operators take their operands by value under the
ordinary `Copy` and move rules. Comparison operators borrow their operands,
as the comparison traits used in T1-T5 require. This confirms
`values.modes.operators` without reopening those trait signatures.

With `let x = 10u32; let total = x + 5;`, passing by value still leaves
`x` available because `u32` is `Copy`. The distinction matters for a
non-`Copy` numeric value if arithmetic is admitted for that type: ownership
would move into the operation, whereas borrowing would leave the inputs
with the caller. This is a statement of the operand convention, not a
claim that arbitrary user-defined arithmetic is already supported.

Ownership makes input storage available for reuse by an implementation,
subject to its contract. Callers that need to retain a non-`Copy` input
must explicitly clone it where `Clone` is available or use a library
function whose signature borrows it. The owner chose A over borrowing
arithmetic operands read-only, which would preserve inputs but prevent
the operation from consuming or mutating their owned storage.

This decision keeps comparison borrowing and arithmetic value modes
fixed, without choosing ownership from later uses or implicitly cloning
an operand. Primitive numeric operands remain inexpensive copies. The
mode rule itself needs no runtime ownership tracking, and no compilation
speedup or allocation elimination is claimed without measurement.

This choice does not introduce arithmetic traits, enable additional
operator overloads or decide a new temporary-borrowing facility. It does
not change pure logical arithmetic, arithmetic failure conditions,
compound-assignment mutation rules or generic dispatch policy.
Reconciliation is deferred with the rest of the section.

### T12: target widths for `usize` and `isize`

Accepted A: `usize` and `isize` have the compilation target's pointer
width, with the corresponding unsigned and signed ranges. They are 32-bit
on a 32-bit target and 64-bit on a 64-bit target. The width never comes
implicitly from the host running the compiler. Fixed-width types retain
their widths.

For example, `let n: usize = 4294967296;` fits on a 64-bit target but is
an out-of-range source literal on a 32-bit target under C15. A `u64` value
converted to `usize` needs a range check on a 32-bit target under the
existing checked-conversion rule, whereas every `u64` value fits a 64-bit
`usize`.

Literal validation, constant evaluation, standard-library bounds and
contracts, Rust/Lean checking, layout and both backends must use the same
target facts. A proof or cached result that depends on a 64-bit bound
cannot be reused for a 32-bit target without validating the relevant
assumptions. TYPES.md choice 8 and
[std-library-gaps](std-library-gaps.md) item 4 record implementation gaps:
the current hardcoded 64-bit convention and generated library bounds must
be reconciled later.

The owner chose native pointer-sized storage and arithmetic over B, which
would keep both types 64-bit on every target. Uniform numeric width is
already available through `u64`/`i64`. This is a compile-time target
choice, with no runtime width dispatch. It does not decide which targets
must be implemented now, integer/pointer casts, maximum allocation sizes,
other ABI details or new numeric conversion semantics. The proof-checking
scope is settled in T12a below; T12b records concrete-width lowering.

### T12a: target scope of integer proofs

Accepted A: check proof obligations for the selected compilation target
by default. A build for several targets validates each target's
obligations; reuse is allowed only when the proof's assumptions remain
valid. A successful build makes no verification claim for unbuilt targets.
The owner accepted this after asking how bounded snapshots, overflow
proofs and target widths fit together.

The existing snapshot/model distinction supplies the intended account.
For target width `W`, `Snap<usize>` is a compiler-owned bounded unsigned
integer with mathematical range `0 <= n < 2^W`; `Snap<isize>` is bounded
signed with `-2^(W-1) <= n < 2^(W-1)`. Their models are `Nat` and `Int`.
These are descriptions of the ranges, not new source type names, a
nominal alias to a fixed-width runtime type, or a choice of the kernel's
internal representation. As with other integer snapshots, the named
snapshot conversion exposes a mathematical value with its range fact.
Logical code normally captures the mathematical model; it does not apply
ordinary arithmetic operators to bounded snapshots.

For unsigned `a + b`, the individual input bounds do not imply that the
sum fits. The additional goal is `a + b < 2^W`, equivalently
`a + b <= usize::MAX`, in mathematical arithmetic. For signed addition it
is `-2^(W-1) <= a + b < 2^(W-1)`. For example, two unsigned inputs equal
to `2^31` fit at either width; their sum fits at 64 bits but not at 32.
An illustrative signature can state the required assumption explicitly:

```rust
fn add(a: usize, b: usize) -> (r: usize)
    needs(@(a + b <= usize::MAX))
    gives(@(r === a + b))
{
    a + b
}
```

Inside the contract, addition is unbounded `Nat` arithmetic, so the
precondition itself does not overflow. A caller must establish it for the
target's bound. Without this precondition, ordinary runtime addition
remains checked and aborts on overflow under `ops.split`; it is not
rejected merely because an overflow-safety proof was not supplied. A `gives`
clause alone proves only partial correctness, not absence of abort.
The provisional `ops.checked.elide` rule concerns removing checks proved
unnecessary; T12 does not settle that separate policy or claim that the
compiler implements it.

The owner chose this over requiring every ordinary build to establish
obligations for all supported pointer widths. That alternative would give
a stronger portability requirement, but add work or proof complexity even
for code intended for one target and require a defined set of widths.
Selected-target checking keeps ordinary compilation focused on the
artifact being built and supports target-specific bounds.

Under A, a reusable lemma may still be proved parametrically in `W` and
instantiated with the selected target's width. This is proof reuse, not a
new runtime width parameter or an automatic all-target guarantee. Target
facts must agree throughout the pipeline and be part of the relevant
proof/cache identity; an assumption specific to 64 bits cannot be silently
used at 32 bits. Reconciliation remains deferred with this section.

### T12b: concrete integer widths before core validation and code generation

Accepted the owner's refinement: fix the numeric representation of
`usize`/`isize` early from the selected Proverb compilation target, and
emit concrete-width types even when exporting source for another language.
For 32-bit targets, use unsigned/signed 32-bit integers; for 64-bit
targets, use unsigned/signed 64-bit integers. A future Rust exporter must
therefore represent these values as `u32`/`i32` or `u64`/`i64`, rather than
leave their width to the downstream Rust compiler's `usize`/`isize`.
C emission uses the corresponding fixed-width integer representation;
native lowering uses the corresponding explicit machine width.

Target facts must be available before source literal range checks,
constant evaluation and proof obligations depend on them. Lower the
numeric width to a concrete bit count during elaboration, before the
resulting core and proofs are validated. Core numeric types, snapshots,
bounds, operation contracts and the erased runtime IR must agree on that
width. The existing `int(size, sign)` wording in `core.syntax.types` needs
reconciliation; a checked target-specific artifact must not defer the
meaning of `size` to its eventual backend or host machine.

This is representation lowering, not a source-language alias declaration.
Keep `usize`/`isize` as distinct source primitive identities through source
type checking, trait/implementation selection and any later stage
that still needs those identities. Preserve resolved declaration and
instance identities when lowering; sharing a machine representation must
not merge distinct implementations or silently permit new source
conversions. Diagnostics should retain the programmer's type names.
This does not choose a new general generic-specialization policy.

At a downstream-language API or ABI boundary that requires its native
size type (for example, Rust slice indexing), the backend supplies an
explicit, justified adaptation. That boundary conversion must not
reintroduce target-dependent integer widths throughout the generated
program, truncate values silently or change Proverb's overflow semantics.
The generated artifact must retain and enforce the relevant target
requirements. Changing its downstream compilation target cannot silently
invalidate the bounds, layouts or proofs established for the Proverb
target; supported retargeting requires validation of the new assumptions.
Fixed-width emitted integers alone do not establish cross-target layout
or ABI portability.

Width resolution introduces no runtime width dispatch. It does not add a
Rust backend now, choose new foreign-interface eligibility rules or settle
the separate provisional overflow-check-elision policy. Reconcile the
specification, independent Lean/Rust references, compiler, libraries and
litmus later in the same section's background work.

### T13: the source and destination types supported by `as`

Accepted A for ordinary numeric casts: `as` accepts integer source and destination types,
including `usize`/`isize` with T12's selected target bounds. Floats and
booleans are excluded. Preserve the existing `char`-to-`u32` exception in
`text.char`, which the original brief overlooked and the owner explicitly
included in the subsequent assurance proposal. This settles the ordinary
integer cast boundary without removing that established character case.
The existing integer conversion behavior preserves
the mathematical value when it succeeds and aborts if the value is out of
range, including when changing signedness. The owner's follow-up on
trait desugaring and `needs` is considered separately in T13a below;
no change to that failure policy is accepted by this decision alone.

For example:

```rust
let wide: u64 = 42u8 as u64;       // accepted: preserves the value
let n: u8 = 300u16 as u8;         // integer cast; aborts if evaluated
let flag: u8 = true as u8;        // rejected: bool is not an integer type
let code: u32 = 'A' as u32;       // accepted: existing text.char exception
let rounded: u32 = 3.5f64 as u32; // rejected: float conversion is not defined here
```

The out-of-range integer cast is a checked operation, not an out-of-range
source literal: `300u16` itself fits its type. Constant-evaluation failure
reporting remains a separate concern. The owner chose the small uniform
rule over broader primitive casts with category-specific rounding,
invalid-input and range behavior. Rust's broader `as` casts and truncating
narrowing casts are not adopted. Future named conversions need their own
explicit contracts.

The existing named `truncate`, `try_from`, signedness bit casts, float
`to_bits`/`from_bits` and byte conversions retain their specified roles.
This decision does not introduce pointer casts or arbitrary user-defined
casts. Whether integer conversions use a trait and how their methods
are implemented remain separate from this accepted type boundary.

### T14: unary negation of unsigned integers

Accepted A: bare unary `-` rejects operands of runtime unsigned integer
types, including `usize`, during type checking. This includes `-1u32`
and `-0u32`; a proof that an operand is zero does not make the operator
admissible. Negation does not implicitly choose a wider signed result
type. This confirms TYPES.md choice 3 and matches Rust's unsigned
unary-minus boundary.

```rust
let x: u32 = 5;
let a = -x;                 // rejected: unsigned operand
let b = -0u32;              // rejected even though zero is representable
let c = x.wrapping_neg();   // explicit modulo-2^32 result: 4294967291
let d = -(x as i64);        // all u32 values and their negatives fit i64
```

Use an explicit named method for modular or fallible negation, or convert
to a suitable signed type before negating. The existing `wrapping_neg`,
`checked_neg`, `overflowing_neg` and `saturating_neg` retain their separate
meanings. Whether an assurance-generic named unsigned `neg<A>` is also
provided is coordinated with RFC 0003's method coverage; this decision
does not ban such a named method.

The rejected alternative admitted unsigned unary minus only with a proof
that the operand equals zero. The owner chose a simple, value-independent
type rule over proof work for that sole representable case. No runtime
check, new general operator-overloading rule or change to literal
inference follows. Logical `Nat`/`Int` operations and RFC 0003's assurance
policy are outside this decision. Specification and implementation
reconciliation remain deferred.

### T15: signed division and remainder in code and logic

Accepted B: runtime signed integer `/` and `%` and logical `Int` `/` and
`%` use truncating division and its corresponding remainder. For a
nonzero divisor, division rounds toward zero, and a nonzero remainder has
the dividend's sign. The mathematical quotient and remainder satisfy
`a = (a / b) * b + a % b` and `abs(a % b) < abs(b)`. Runtime results agree
with their logical expressions on the admitted, representable cases.
Unsigned runtime and logical `Nat` division/remainder are unchanged.

| Operands | Quotient | Remainder |
|---|---|---|
| `-7`, `3` | `-2` | `-1` |
| `-7`, `-3` | `2` | `-1` |
| `7`, `-3` | `-2` | `1` |

Proverb's source notation is independent of Lean's default notation. Map
logical signed `/` and `%` to explicit definitions corresponding to
`Int.tdiv` and `Int.tmod`, directly or through named wrappers. Do not
translate them to Lean's default `Int` `/` and `%`, which are Euclidean.
The independent Rust logical implementation and proof kernel must agree
with these definitions; any solver translation must also preserve the
truncating meaning rather than substitute an ambient Euclidean operator.
These definitions and their checked lemmas introduce no new trusted axiom.

Contracts can therefore write `r === a / b` or `r === a % b` to describe
the corresponding admitted runtime operation without special truncating
helper names at each use. The owner preferred this source-level
consistency over option A's differing meanings across the two layers.
Lean already provides both conventions, so its default notation is not a
reason to expose that split in Proverb. Option C's Euclidean runtime
operations are not adopted.

Keep an explicitly named Euclidean logical remainder for modular
arithmetic. Writing that helper as `emod` here, the signed wrapping formula
must become:

```text
emod(x + pow2(W - 1), pow2(W)) - pow2(W - 1)
```

For an 8-bit result and mathematical `x = -129`, this is `127`; substituting
truncating `%` would incorrectly give `-129`. Reconcile all affected signed
wrapping contracts and their proofs accordingly. `emod` here denotes the
required operation, without prescribing a new module layout or final
public spelling. Explicit Euclidean operations map to Lean's corresponding
Euclidean definitions. Logical helpers are erased; this choice adds no
runtime wrapper calls or correction instructions to ordinary signed `/`
and `%`.

Preserve logical totality: `a / 0 = 0` and `a % 0 = a`, also satisfied by
Lean's truncating definitions. This does not authorize runtime division
or remainder by zero. Runtime range/proof requirements still apply, and
RFC 0003 owns the arithmetic assurance policy. T16 separately settles the
exceptional runtime `MIN % -1` case through a static precondition, without
adopting another language's panic or undefined behavior.
Logical `Int` remains unbounded, so runtime representability is still a
separate obligation. Constant evaluation follows the expression's layer.

The later reconciliation must cover negative dividends and divisors,
logical zero-divisor results, correct runtime-to-logical facts, and signed
wrapping values on both sides of the type's bounds in the independent
Rust/Lean references and applicable litmus. Only the decision is recorded
now; implementation and proof validation remain deferred.

### T16: the runtime signed remainder of MIN by -1

Accepted A: for a fixed-width runtime signed integer type `T`, bare
`a % b` requires proof of both `b != 0` and
`!(a == T::MIN && b == -1)`. `%=` has the same arithmetic obligation.
For `isize`, use T12's selected target width. The restriction is uniform
across targets and optimizations, including constant expressions; bare
runtime `MIN % -1` is rejected even though its mathematical remainder is
zero. A fact that the divisor is positive discharges both conditions.

The extra condition excludes the overflowing quotient used by some
native remainder implementations and disallowed by C/C++ and relevant
backend operations. This is deliberately stronger than requiring only
that the remainder result fit. The owner chose the static obligation to
permit direct safe lowering without automatically inserted tests or
corrections. It does not adopt undefined behavior or Rust's runtime panic.
An undischarged obligation is a compile-time error.

**Logical `Int` is unbounded.** It has no bit width and no minimum value,
so no `MIN / -1` overflow restriction applies to its arithmetic. Using the
mathematical value corresponding to `i32::MIN` as an example:

| Logical `Int` expression | Result |
|---|---|
| `-2147483648 / -1` | `2147483648` |
| `-2147483648 % -1` | `0` |

T15's explicit Lean `Int.tdiv`/`Int.tmod` correspondence applies as before.
A capture of a runtime signed value can carry facts about its original
range, but operations on its logical `Int` model remain unbounded; the
runtime width does not become an arithmetic limit on that model. The
runtime remainder agrees with logical remainder whenever its runtime
preconditions are met. Logical totality at zero is also unchanged.

For callers that need zero for the exceptional pair, ordinary explicit
code remains available. Given proof that `b != 0`,
`if b == -1 { 0 } else { a % b }` covers every signed input; the else-branch
fact proves the extra obligation. A library helper may express this
broader domain without abort permission. This pattern does not establish
a new library API, and the compiler does not insert it for bare `%`.
Option B, automatic handling of the pair by bare remainder, is not adopted.

This settles the runtime edge case left open by T15 without changing its
rounding, unsigned remainder or RFC 0003's assurance policy. Carry the
stronger signed remainder precondition into the corresponding contracts
and core checks. Later reconciliation must cover constant and generic
operands, `%=` and explicit handling, keep logical results unrestricted,
and verify that C/native lowering cannot evaluate an invalid operation.
Specification, Rust/Lean, library and litmus reconciliation remain deferred.

Prior art: [Rust overflow](https://doc.rust-lang.org/reference/expressions/operator-expr.html#overflow),
[C++ multiplicative operators](https://eel.is/c++draft/expr.mul), and
[LLVM signed remainder](https://llvm.org/docs/LangRef.html#srem-instruction).

### T17: whether to provide saturating shift methods

Accepted A: omit `saturating_shl` and `saturating_shr` from the initial
standard integer API. During reconciliation, narrow `ops.int.variants`
so its four-family promise does not mechanically apply to shifts and
remove the two unsupported generated declarations. Retain `wrapping_shl`
/ `wrapping_shr`, `checked_shl` / `checked_shr`, and `overflowing_shl` /
`overflowing_shr`. Saturating `add`, `sub`, `mul` and `neg` are unaffected.

The old promise had no contract distinguishing saturation of a result
from clamping a count. For `1u8.saturating_shl(8)`, these interpretations
could yield 255 or 128; allowing all bits to shift out would instead yield
zero. Right shift has no ordinary overflowing numeric result to clamp.
The owner chose the smaller API over introducing a saturating left-scale
operation paired with a right shift accepting unrestricted counts.

Applications needing such scaling can use an explicit helper; a future
library addition can be designed for a concrete use. No implicit tests or
new saturating operator are added. Preserve the `u32` count type, the
bare-shift obligation `n < W`, and signed right shift's sign extension.
Exact result/flag contracts for the retained shift families are settled
separately by T18. This decision does not accept every existing generator
convention. The spec, library, Rust/Lean and litmus changes remain deferred.

### T18: results and flags of the retained shift methods

Accepted A: checked and overflowing shifts check the count only, matching
Rust. For runtime width `W` and a `u32` count `n`:

| Operation | Result/condition |
|---|---|
| Bare `x << n`, `x >> n` | Require proof `n < W`; no inserted count test |
| `x.checked_shl(n)`, `x.checked_shr(n)` | `Some` of the ordinary shift if `n < W`; `None` otherwise |
| `x.wrapping_shl(n)`, `x.wrapping_shr(n)` | Ordinary shift by `n % W` |
| `x.overflowing_shl(n)`, `x.overflowing_shr(n)` | The wrapping result and a flag exactly equal to `n >= W` |

For a valid count, left shift discards bits beyond width `W` and inserts
zero low bits. Read the remaining bits in the result type's signedness;
this can change a signed result's sign. Unsigned right shift inserts
zeros; signed right shift preserves the already-decided sign extension.
These are bit operations, not a promise that mathematical multiplication
or division by a power of two is lossless. No discarded-bit or arithmetic
range condition is added to bare shifts. Compound shifts have the same
bit results and count obligation.

```rust
128u8.checked_shl(1)       // Some(0): count fits; high bit is lost
128u8.overflowing_shl(1)   // (0, false): flag describes the count
1u8.checked_shl(8)         // None
1u8.wrapping_shl(8)        // 1: count becomes 0, not a shift yielding 0
1u8.overflowing_shl(8)     // (1, true)
64i8.checked_shl(1)        // Some(-128): resulting bit pattern is signed
3u8.checked_shr(1)         // Some(1): a low bit is discarded
```

These contracts give simple predicates and standard bit operations. Their
cost is that a successful checked shift, or a false overflow flag, says
nothing by itself about preserving the operand's numeric magnitude or
recovering its discarded bits. Callers needing that stronger guarantee
can require a separate proof or use a deliberately named exact-shift
helper. No such new library API is accepted by this decision.

Formalize signed results using width-indexed bit representations and
checked logical definitions. A signed left result can
be described by retaining the low `W` bits of `x * 2^n` and decoding two's
complement; use the explicitly named Euclidean remainder from T15 for
normalizing negative logical values. Signed right shift is floor division
by the positive `2^n`, so `-3i8 >> 1` is -2 while logical/runtime
truncating `-3 / 2` is -1. Its contract must use an explicit floor/bit
operation, not rewrite it to T15's bare logical `/`. Logical `Int` is not
made fixed-width by these definitions; width belongs to the modeled
runtime operation. These facts preserve the existing sign-extension rule.

Apply T12's target width to `usize`/`isize`, with identical Rust/Lean and
backend results. Lower signed shifts in C without undefined signed left
shift or unvalidated assumptions about signed right shift. Keep discarded
bits, invalid counts, negative operands and target widths in later model,
litmus and backend coverage. T18 does not add unbounded/rotating/exact
shift APIs or revise RFC 0003's assurance policy. The rejected alternative
would have made the named checked/overflowing methods report information
loss as well as an invalid count. The owner accepted the count-only
contracts; specification, Rust/Lean, library and litmus reconciliation
remain deferred.

Prior art: [Rust checked shifts](https://doc.rust-lang.org/std/primitive.u8.html#method.checked_shl),
[wrapping shifts](https://doc.rust-lang.org/std/primitive.u8.html#method.wrapping_shl), and
[overflowing shifts](https://doc.rust-lang.org/std/primitive.u8.html#method.overflowing_shl).

### T19: zero inputs to leading_zeros and trailing_zeros

Accepted A: `leading_zeros` and `trailing_zeros` accept every value of
the runtime integer type, with no nonzero-input proof obligation. Both
return `W` on zero, where `W` is the type's width. They count zeros from
the most significant or least significant end, respectively, stopping at
the first set bit or at the end of the representation. Results have type
`u32` and lie in `0..=W`; a result equals `W` exactly when the input is zero.

```rust
0u8.leading_zeros()    // 8
0u32.trailing_zeros()  // 32
8u32.leading_zeros()   // 28
8u32.trailing_zeros()  // 3
```

Counts concern the runtime type's finite bit representation, including
signed two's complement; `-1i8` has zero leading and trailing zeros.
T12's selected target width applies to `usize`/`isize`. Logical `Int`
remains unbounded: the logical contract describes a finite representation
of a runtime value, not an intrinsic bit width of every `Int`.

The owner chose the natural total result for empty bit masks over a
nonzero-only public domain. Some targets provide the zero result directly;
others may need additional instructions. Do not promise universal zero
cost. Established nonzero facts may permit omitting zero handling, but
that optimization must be justified and measured during reconciliation.
Any necessary handling belongs in the method's verified implementation or
justified lowering; invoking a zero-undefined primitive without its
precondition is not permitted. This decision introduces no new trusted
intrinsic, implicit abort, or separate nonzero-only API, and does not
change the no-test policy for bare arithmetic operators.

Later Rust/Lean, contract, litmus and backend checks must cover zero,
one-bit values, signed negatives and widths. Population counts, rotations,
byte permutations and conversion coverage remain separate reconciliation
work. Only the decision is recorded here; implementation remains deferred.

Prior art: [Rust leading zeros](https://doc.rust-lang.org/std/primitive.u32.html#method.leading_zeros)
and [trailing zeros](https://doc.rust-lang.org/std/primitive.u32.html#method.trailing_zeros).

### T20: signed sources and wider destinations in truncate

Accepted A: `T::truncate(x)` takes the source integer's mathematical value
modulo the destination width, then interprets those bits in the destination
type. For destination width `W`, let `r = emod(x, pow2(W))`, where `emod`
denotes T15's explicit Euclidean remainder. An unsigned destination returns
`r`; a signed destination returns `r` below `pow2(W - 1)` and
`r - pow2(W)` otherwise. This use of `emod` does not prescribe a new public
helper spelling. Do not substitute T15's truncating logical `%` on negative
inputs.

The operation sign-extends signed inputs when widening, zero-extends
unsigned inputs, retains low bits when narrowing, and reinterprets
signedness at the same width. It preserves the mathematical value whenever
that value fits the destination.

| Expression | Result |
|---|---|
| `u8::truncate(300u16)` | `44` |
| `i8::truncate(255u16)` | `-1` |
| `u16::truncate(-1i8)` | `65535` |
| `i16::truncate(-1i8)` | `-1` |
| `i16::truncate(255u8)` | `255` |

The owner chose consistency with mathematical values and ordinary sign
extension over always zero-extending the source's finite bit pattern.
That rejected alternative would have made `i16::truncate(-1i8)` equal 255.
For raw source bits, the existing same-width bit cast expresses the intent:
`u16::truncate(x.cast_unsigned())` yields 255 when `x: i8` is -1.

These numeric results match Rust's integer-to-integer casts, without
adopting Rust's broader `as` policy for Proverb. `truncate` always returns
a value with no range check or fit-proof obligation. Its mathematical
formula is a contract; generated code uses ordinary integer extension,
truncation and bit interpretation, not arbitrary-precision arithmetic or
runtime Euclidean division for this conversion.

Apply the contract to the integer pairs already promised by
`ops.int.convert`, including T12's selected widths for `usize`/`isize`.
`try_from` remains value-preserving and returns `Some` exactly when the
source value fits, otherwise `None`. No float, Boolean, character or
pointer inputs are added. `cast_signed`/`cast_unsigned` and RFC 0003's
`as`/`narrow` policy are unchanged. The declaration mechanism and generic
call syntax remain coordinated with that work; this decision introduces
no new general conversion trait.

Later reconciliation must cover signed/unsigned sources and destinations,
widening, narrowing, equal widths, value preservation when representable,
and target-dependent pairs in Rust/Lean and applicable litmus. No
specification, compiler, model or library implementation changes occur in
this recording-only step.

Prior art: [Rust integer casts](https://doc.rust-lang.org/reference/expressions/operator-expr.html#numeric-cast).

### T21: rotation counts at or beyond the integer width

Accepted A: `rotate_left(n)` and `rotate_right(n)` accept every `u32`
count and rotate by `n % W`, where `W` is the runtime integer's width.
Zero and full-width turns are identities. Bits leaving one end return at
the other; no bits are discarded. Signed integers rotate their finite
two's-complement representation and interpret the resulting bits as
signed. Rotation does not sign-extend like signed right shift. The result
has the same type as the input, with no count proof or abort permission.

```rust
0x81u8.rotate_left(1)   // 0x03
0x81u8.rotate_left(8)   // 0x81: a complete turn
0x81u8.rotate_left(9)   // 0x03: one turn plus one bit
(-128i8).rotate_left(1) // 1: the sign bit moves to the low position
```

Left and right rotations by the same count are inverses and preserve
population count. The owner chose the circular operation, matching Rust,
over requiring proof of `n < W`. The latter could avoid normalization on
some targets, but rejects harmless full turns and makes callers normalize
counts themselves. T18's shift contracts remain unchanged.

Normalization computes the method's result; it is not a failure test.
Native rotate instructions often supply count masking; other targets may
need explicit normalization. The current power-of-two widths allow a
mask, but no universal instruction-count or zero-cost promise follows.
Use T12's selected width for `usize`/`isize`; the logical contracts do not
make logical `Int` bounded.

Later lowering must handle zero normalized counts without evaluating a
shift by `W` in a naive `(x << k) | (x >> (W - k))` expansion, and preserve
signed bit patterns without undefined operations. Independent models and
tests must cover zero/full/multiple-width counts, `u32::MAX`, signed values,
inverses and target widths. No new rotate operator, trusted primitive or
extra bit-method family is introduced. Implementation remains deferred.

Prior art: [Rust rotations](https://doc.rust-lang.org/std/primitive.u32.html#method.rotate_left).

## Existing accessor rule

`fn.accessor` already states that a result mode `&T` yields a read-only
place, `&mut T` yields an exclusive place, and a plain result `T` is an
owned value. `values.place` includes accessor results among places. Apply
these rules to resolved function and method signatures during the later
reconciliation. The type checker's temporary treatment of unknown calls
and all method calls as places is not a language rule. This clarification
does not decide a new temporary-borrowing facility or change the existing
accessor origin, extent, alias or mutability rules.

## Existing logical result rule

`fn.result.logical` already permits logical values alongside runtime
results, with later result types and `gives` referring to earlier logical
results. Thus `-> (found: bool, i: Nat)` has both components at source
level; erasure of the logical component is a later operation. Choice 7 in
TYPES.md does not need a new decision to remove that source-level
component. The runtime checker's unknown placeholder is an implementation
boundary, not permission for the complete pipeline to leave its type
unchecked.

## Coordination with RFC 0003

### T13a/T13b: conversion and assurance work delegated to PR 46

At the owner's direction, [PR #46](https://github.com/nikhilgarg28/proverb/pull/46)
(RFC 0003) is the home of the overlapping needs/gives, fungibility, root
capability, assurance, arithmetic and cast decisions. The reviewed head is
`554dde7efbafcf9785174c9ab75a6334554be302`. It is a draft design PR; its
recorded owner choices are preserved without accepting all its remaining
recommendations. Do not reopen these topics as independent decisions here.

The newer proposal uses `@(A::exempt() || p)` and an explicit assurance type
argument, rather than this discussion's `Bound(p)` family. It includes the
root grant at main/foreign entry boundaries, unit, fixed primitive casts,
`char` to `u32`, and the development/release compilation distinction.
Earlier T13a A-C and `IntFrom` sketches are historical alternatives, not a
second implementation plan. T13's older checked-narrowing behavior stays
the current baseline until the relevant RFC revision is accepted.

[assurance-arithmetic](assurance-arithmetic.md) now tracks integration and
retains our static arithmetic audit as input to RFC 0003 F23. It is a task,
not another decision queue. The contracts/capabilities work gets its own
build stream. This batch retains T1-T12, T12a/T12b, remaining numeric
contracts and the independent type/expression work, and integrates against
that build where required. Target widths and concrete-width lowering stay
owned by T12; partial generic-argument syntax is coordinated with #46.

## Review and reconciliation workflow

The type/expression and connected numeric batch is complete: T1-T21,
including T12a/T12b, are recorded. T13a/T13b remain delegated to RFC 0003,
not separate accepted decisions or a second implementation plan.

| Original TYPES.md choice | Resolution |
|---|---|
| 1: comparisons | T1-T5 |
| 2: integer casts | T13; later assurance revision coordinated with RFC 0003 |
| 3: unsigned unary minus | T14 |
| 4: struct logical fields | T6 |
| 5: method visibility | N4, cross-recorded above |
| 6: calls as places | Existing accessor rule above |
| 7: logical results in source tuples | Existing logical result rule above |
| 8: target-sized integer widths | T12/T12a/T12b |
| 9: non-tail control-flow expressions | T7 |

T8-T11 settle the connected accessor, matching, logical-index and operand
mode choices. T15-T21 settle the remaining division, shift, bit-method and
conversion boundaries reviewed in this batch. The existing population
count, byte order and byte-conversion rules still need precise logical
contracts and coverage; this is reconciliation work, not another pending
alternative selected by this record. Other questions in
[std-library-gaps](std-library-gaps.md), such as fractions and associated
bounds, remain open in their own groups.

Continue through [type-checking-reconciliation](type-checking-reconciliation.md):
first a specification/design PR, then a separate model/compiler build PR,
with RFC 0003's independent needs/assurance build coordinated rather than
duplicated. The previously paused background handoff must include this
entire expanded batch. Do not publish the earlier T1-T11 subset as complete.
Use isolated worktrees; preserve one amended commit for the design section.

The owner chose `using`, borrowing and cleanup as the next foreground
group. PR #45/RFC 0002 is now on main as a proposed design, with its owner
decisions still open; use that record rather than create a competing try
protocol. Preserve already accepted core holds, restoration and token
rules, and coordinate with PR #35 and the generic-core dependency.

The owner's recording-only foreground workflow is unchanged. Reconcile
Rust, Lean, the remaining pipeline, standard-library declarations and
litmus in the background after the specification PR. This issue is closed
only as a decision record, not as a claim that those changes are implemented
or that their proofs have been checked.

## Log

### 2026-11-30, type checking

Raised with the type checker, which had to choose.

### 2026-11-30, owner, in conversation on #11

Decided, as Rust has them: a number nothing fixes is an `i32` or an
`f64`; `&`, `|` and `^` are defined on `bool`; `let x;` is part of the
language, assigned before it is read and once unless `mut`. A shift
amount is a `u32`, against Rust's any integer type. The rules are in
#12; the checker follows them in the pull request stacked on #11. The
other three choices remain open.

### 2026-12-01, owner, name-binding review (N4)

Accepted the split between ordinary method visibility and inherited
interface-member visibility after comparing it with Rust. Recorded in
resolution-choices; this closes the method-visibility subquestion only,
not the other type-checking choices or their implementation work.

### 2026-12-01, owner, type-checking review (T1)

Accepted conditional equality for tuples, arrays, slices, `Option` and
`Result`, including element/variant semantics, component-based `PartialEq`
and `Eq` bounds, and explicit implementation or derive for user types.
After comparing with Rust, accepted ordinary conditional library
implementations and checked compiler-generated tuple implementations with
no fixed arity cap. Retained same-type comparison, the restriction on
general blanket implementations, checked agreement with logical models,
and the existing development/release generic compilation policy. The
owner replied, "Yep I agree with everything."

Record only now, in the type-checking section's single local commit.
Ordering and the other type-checking questions remain open; keep this
multi-question issue open until its remaining decisions are settled.

### 2026-12-01, owner, type-checking review (T2)

Accepted the proposed standard aggregate ordering after asking whether it
matches Rust. It does for the same-type comparisons under discussion:
lexicographic products/sequences, a shorter equal prefix first, `None`
before `Some`, `Ok` before `Err`, and propagation of an unordered component
comparison when reached. The owner said, "If so, yes let's adopt them."
Retain T1's checked tuple generation without Rust's current fixed library
arity limit; no cross-type comparison support is added. Record only and
amend the existing section commit; implementation remains deferred.

### 2026-12-01, owner, type-checking review (T3)

Accepted `PartialOrd` and `Ord` for `bool`, with `false < true`, after the
comparison with Rust and the example of a Boolean field in a tuple sorting
key. The owner replied, "Yep" to the recommendation. Record only and amend
the section's existing commit; defer implementation with the other
type-checking decisions.

### 2026-12-01, owner, type-checking review (T4)

Accepted runtime address equality for same-type `Ptr<T>`, exposed through
`PartialEq` and `Eq` without a pointee equality bound or permission to read
the pointee. The examples distinguished a copied pointer from pointers to
separate zero-sized logical cells with equal addresses. Preserve C16a's
erased identities and separate access authority; comparison supplies no
logical cell or allocation identity, including across address reuse. The
owner replied, "Yep, works" to recommendation A. Record only and amend
the existing section commit; defer model/backend reconciliation and tests.

### 2026-12-01, owner, type-checking review (T5)

Accepted `PartialOrd` and `Ord` for same-type `Ptr<T>` over runtime
addresses, including unrelated allocations, after comparing with Rust.
Keep the order consistent with T4's address equality and independent of
pointee bounds, read permissions and logical identities. The presented
implementation obligation requires a defined address-comparison lowering
for C instead of unrestricted relational comparisons on C pointers. The
owner replied, "Yep let's do it" to recommendation A. Record only and
amend the section commit; defer model and pipeline reconciliation.

### 2026-12-01, owner, type-checking review (T6)

Chose A: explicitly supply every struct field, including proof, logical
data and permission fields, with explicit `_` available for a checked
proof obligation. This replaces the recommendation to allow omitted proof
fields. The owner also stated the guiding principle: Proverb is a language
for AI agents; extra boilerplate is acceptable, while fast runtime, fast
compilation and strong guarantees from signatures matter. Recorded that
principle in AGENTS.md for future work. Record only and amend the existing
section commit; implementation remains deferred.

### 2026-12-01, owner, type-checking review (T11)

Accepted A: runtime arithmetic takes operands by value, copying `Copy`
operands and moving non-`Copy` operands, while comparisons borrow. Keep
ownership fixed and explicit, with no implicit cloning or selection based
on later uses. The example used a copied `u32`; the discussion explained
the storage-reuse opportunity for an owned non-`Copy` numeric value if
arithmetic is admitted for that type, and Rust's by-value `Add` signature.
The owner replied, "Yep." This does not add operator-overloading features.
Record only and amend the existing section commit; implementation remains
deferred.

### 2026-12-01, type-and-expression batch handoff

T1-T11 are accepted. Prepare the specification PR and then reconcile the
affected pipeline in an isolated background checkout, preserving the
single amended design commit. Keep the numeric subquestions open and do
not adopt unaccepted proposals from another section. Current upstream has
adopted numbered RFCs; use that process for the specification record.
PR #35's latest log records the owner's order: generic core declarations
are designed and built first in PR #44/RFC 0001, then `using`. Preserve
that order and its accepted E8/E9 decisions, while leaving RFC 0001's
unaccepted design choices undecided. Foreground discussion proceeds to
the using/borrowing/cleanup group.

### 2026-12-01, owner, type-checking review (T7)

Accepted A: a non-tail block-form expression without `;` must produce unit
when it completes normally; `;` explicitly discards a result only where
the ordinary `Discard` and drop rules allow it. Preserve final-expression
results, divergence and the prohibition on discarding linear values. The
owner replied, "Yes" after the examples and comparison with Rust. Record
only and amend the existing section commit; implementation remains
deferred.

### 2026-12-01, owner, type-checking review (T8)

Accepted A with the restoration refinement after asking how the yielded
places join back together. One parent hold governs the returned views;
restore all views and nested holds, account for permissions and retained
parts, and establish parent invariants and checked final facts before
restoring access to the original arguments. This is static restoration,
with no buffer-copying join or runtime borrow counters. The accessor must
justify restoration for the mutations its exposed types and modes permit;
stale proofs and hidden caller obligations cannot supply it. The owner
replied, "Okay yeah sounds good" after the explanation of these conditions
and the current Rust/Lean accessor-body verification gap. Record only and
amend the section commit; model and pipeline reconciliation remain deferred.

### 2026-12-01, owner, type-checking review (T9)

Accepted A after comparing with Rust. Permit replacing the matched place
in an arm with no pattern bindings, subject to existing ownership and
assignment rules, including `!Discard` and versioned facts. Retain
lexical payload borrows: a named pattern binding prevents whole-place
replacement for the arm even if unused or no longer used. Rust also
accepts those latter cases through non-lexical lifetimes; the owner agreed
to retain Proverb's local lexical rule, replying, "Sure, sounds good.
Let's do it." Record only and amend the existing section commit;
implementation remains deferred.

### 2026-12-01, owner, type-checking review (T10)

Accepted A: user-defined logical structs made opaque by privacy qualify
as logical parameter types for runtime structs, enums and unions. Retain
variables or named constants as arguments, erased indices, existing
visibility requirements and the separation between type indices and
freshness. The examples used graph identities and node handles, with
arenas and sessions as further uses. The owner replied, "Yep, let's go
with A. Please record it and continue." Record only and amend the existing
section commit; implementation remains deferred.

### 2026-12-01, owner, numeric scope added to the type batch

The owner asked to go through numeric and target-width questions now and
include them in this same batch of type-related spec changes. This
supersedes the earlier handoff's separation of numeric questions. Paused
the scheduled reconciliation task, retained T1-T11 and the single amended
commit, and kept the foreground on the type branch. The next pending
decision is T12 on `usize`/`isize` widths. The using/borrowing/cleanup
group follows the expanded batch; no decision for that group was made.

### 2026-12-01, owner, numeric review (T12)

Accepted A: target-sized `usize` and `isize`. The owner replied, "A is good"
and asked how snapshots, overflow proofs and checking across target widths
work. Recorded the accepted width choice and a pending T12a brief that
explains bounded snapshots versus mathematical models and recommends
checking for the selected compilation target. The follow-up proof policy
has not been accepted. Record only and amend the same section commit;
specification and pipeline reconciliation remain deferred.

### 2026-12-01, owner, numeric review (T12a and T12b)

The owner accepted selected-target proof checking, replying, "This works",
and asked to resolve `usize`/`isize` to concrete-width types early and emit
those types even for a future Rust export target. Recorded T12a as accepted
and T12b as the concrete-width lowering requirement, with source type and
implementation identities preserved until their checks are complete.
Recorded downstream API adaptation and target consistency as requirements
for preserving the already-checked meaning. Amended the same section
commit; specification and implementation reconciliation remain deferred.

### 2026-12-01, owner review continued after T12b

The owner confirmed the target-width lowering explanation and asked to
continue. Prepared T13 on the set of source/destination types admitted by
`as`, recommending the current integer-only boundary while retaining the
already-decided checked integer conversion semantics. T13 is not accepted
yet. The discussion remains recording-only on the same amended commit.

### 2026-12-01, owner, numeric review (T13) and conversion interface question

The owner accepted the integer-only cast boundary, replying, "This works",
and asked whether `as` should desugar to an interface with a proof in
`needs`, and what that interface would look like. Recorded T13 as accepted
and prepared T13a with a proof-required `IntFrom` sketch and the separate
choice between retaining checked `as` and making `as` require a proof.
The interface and any change in failure policy remain proposals. Record
only and amend the section commit; reconciliation stays deferred.

### 2026-12-01, owner, widening-only alternative for T13a

The owner proposed reserving `as` for wider integer types and using explicit
methods, possibly with proof preconditions, for narrower conversions. Added
option C and recommended refining wider width to whole-source-range
containment, including same-range conversions. Recorded the signedness
counterexample, selected-target behavior, and the deliberate rejection of
narrowing `as` even when a particular value is known to fit. This is still
a proposal: the owner has not accepted the range-containment refinement
or a revised failure policy. Earlier accepted records and issue log entries
remain intact. Recording-only work continues in the single amended commit.

### 2026-12-01, owner, broader assurance design and character correction

Recorded the owner's Assurance-based arithmetic proposal in
[assurance-arithmetic](assurance-arithmetic.md), with its static example
audit and unresolved requirements. It supersedes option C as the active
proposal to review, without accepting a new arithmetic/cast policy yet.
Corrected the earlier T13 brief's character exclusion: `text.char` already
permits `char as u32`, and the owner explicitly included that conversion.
The old log remains intact; no existing rule or decided example was
changed. The same single commit carries recording-only work.

### 2026-12-02, owner, coordination with PR 46

The owner asked to deduplicate with PR #46 and expected its own
implementation. Replaced the local T13a/T13b proposal bodies with links and
implementation boundaries for RFC 0003 at `554dde7`. Retained accepted
T1-T13/T12a/T12b content, including the character correction, and every
prior log entry. The narrower static arithmetic audit remains available
for F23. The broader RFC stays draft and is not treated as fully accepted
or implemented. No background implementation is started by this change.

### 2026-12-02, continued numeric review (T14)

The owner asked to continue with the current group's remaining spec
clarifications. Rechecked PR #46 at `554dde7`: proved negation is proposed,
but unsigned operand eligibility is not explicit. Prepared T14 with the
current type-checker rule as option A and proof-restricted unsigned
negation as option B, recommending A. The question remains pending;
recording-only work and the paused background handoff continue.

### 2026-12-02, owner, unsigned negation (T14)

The owner replied "sounds good" to the recommendation. Accepted A:
unsigned unary minus is a type error even for a provably zero operand;
explicit negation methods and conversion to a suitable signed type remain
available. Recorded the decision without changing the specification,
compiler, Lean, library or litmus. Prepared T15 on signed division and
remainder, including the explicit runtime/logical contract boundary. T15
remains pending; the background handoff remains paused.

### 2026-12-02, owner, consistent signed division and remainder (T15)

After comparing C, C++, Go, Python and Zig, the owner chose option B and
proposed mapping Proverb's logical operators to explicit named Lean
operations. Accepted truncating division/remainder at both layers, with
Lean `Int.tdiv`/`Int.tmod` as the explicit logical correspondence and a
named Euclidean helper for signed wrapping contracts. Preserved logical
totality and the separate runtime obligations. The exceptional runtime
`MIN % -1` case remains open. Recording-only work continues in the same
amended commit; no implementation or background reconciliation starts.

### 2026-12-02, continued numeric review (T16)

The owner confirmed the T15 recording and asked what comes next. Prepared
T16 on runtime `MIN % -1`, contrasting an extra static proof obligation
with automatic safe computation of zero. Recommended the static obligation
with an explicit broader-domain helper pattern, in keeping with the
owner's runtime-cost priorities. The question is pending; T15's accepted
rounding rule and all prior log entries remain intact. The background
handoff remains paused and the section retains one amended local commit.

### 2026-12-02, owner, signed remainder precondition (T16)

The owner explicitly accepted option A and emphasized that logical `Int`
is not bounded by any bit size. Recorded the extra proof obligation only
for fixed-width runtime signed remainder, including target-width `isize`,
and clarified that logical division and remainder remain unbounded under
T15. Logical division of the value corresponding to a runtime signed
minimum by -1 yields its positive mathematical magnitude; the logical
remainder is zero. Implementation remains deferred and the same section
commit is amended.

### 2026-12-02, continued numeric review (T17)

The owner asked for the next question. Prepared T17 on the undefined
saturating shift pair, recommending omission from the initial integer API
rather than mechanically extending all four arithmetic families to shifts.
The alternative defines clamped mathematical left scaling and right shift
with unrestricted counts. Preserved already-specified count types and
signed sign extension, and left the retained families' exact contracts
for the next clarification. T17 remains pending; the section stays
recording-only in one amended local commit with background work paused.

### 2026-12-02, owner, omit saturating shifts (T17)

The owner accepted option A and asked for the next question. Recorded
omission of the saturating shift pair, preserving the other arithmetic
families and existing bare-shift rules. Prepared T18 on the retained
families' results and flags, recommending Rust-style count checks and
explicit width-indexed signed contracts. T18 remains pending. All work
is recording-only in the same amended commit; the background handoff
remains paused.

### 2026-12-02, owner, count-based shift contracts (T18)

The owner replied "sounds good" to option A. Accepted the count-only
checked/overflowing predicates, wrapping counts modulo width, fixed-width
bit results and explicit signed logical contracts. Prepared T19 on zero
inputs to leading/trailing zero counts, recommending a total result equal
to the type's width while recording its target-dependent implementation
cost. T19 remains pending; implementation is deferred and the section
still has one amended local commit.

### 2026-12-02, owner, total leading/trailing zero counts (T19)

The owner replied "Sounds good" to option A. Recorded width as the result
on zero, with finite runtime representations and no nonzero precondition.
Reviewed the remaining numeric gaps and prepared T20 on signed-source
`truncate` semantics, keeping its result contract separate from RFC 0003's
conversion/assurance machinery. T20 is pending; foreground work remains
recording-only in the same amended commit and background work stays paused.

### 2026-12-02, owner, signed truncate semantics (T20)

The owner accepted option A, replying "sure, let's do it". Recorded the
value-modulo-destination-width contract, ordinary sign extension and
explicit raw-bit alternative. Preserved RFC 0003's ownership of the
conversion/assurance machinery. Reviewed remaining numeric gaps and
prepared T21 on rotation count admission, recommending all `u32` counts
modulo width. Byte ordering and target-width rules already exist; their
implementation is not treated as a new decision. T21 remains pending,
with the background handoff paused and the same local commit amended.

### 2026-12-02, owner, total rotations and batch completion (T21)

The owner replied "sounds good" to option A. Recorded rotation counts
modulo width, finite signed bit behavior, and the target-dependent cost
of normalization. Reviewed all nine original TYPES.md choices and the
connected numeric gaps: no further choice remains in this batch. Closed
the decision record and added the separate reconciliation task. Rebased
onto current main, retaining the newly merged proposed try RFC and its
open decisions. The expanded background handoff covers T1-T21 and
T12a/T12b, with needs/assurance work coordinated with PR #46 and its build
PR #50. Foreground work remains recording-only in one amended commit.

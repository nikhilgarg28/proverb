# RFC 0187: Proof-directed reinterpretation

- **Status:** proposed
- **Issue:** issues/proof-directed-reinterpretation.md
- **Supersedes:** none

## Summary

Let a programmer supply the target snapshot and prove that a change of
type preserves its representation and every protected obligation. Keep
`coerce` for the stronger structural guarantee and `transmute` for the
familiar byte contract. Implement both in Proverb over checked representation changes. Move the
choice and composition of their proof rules into the library too.

This extends [RFC 0111](0111-repr-and-transmute.md). It would change
[the derive decision](../decisions/transmute-needs-a-derive.md) by admitting
an additional, explicit route. A type author still controls access.
Acceptance adopts the [proposed rules](../../spec/187-proposed-proof-directed-reinterpretation.md)
and the examples below. PR 994 builds them. The shapes under
[What comes later](#what-comes-later) stay refused until a following
change, which needs no new rule.

## Motivation

```proverb
use foundation::mem::Coerce;

#[repr(C)]
struct Local { kind: u8, id: u32 }
#[repr(C)]
struct Wire { kind: u8, id: u32 }

fn headers(xs: &[Local]) -> &[Wire] {
    xs.coerce_ref()
}
```

A move can use `Wire { kind: x.kind, id: x.id }` today. Here a parser has
already validated a million local headers and a consumer expects a slice
of wire headers. The consumer must borrow the **same allocation** for the
same loan, without allocating a second array or reading any gap. On a
target with four-byte alignment for `u32`, each header has three bytes of
padding. Neither header should promise to expose all eight bytes.

The two declarations have a common structural part with ordered field
types, offsets and stride. The library can prove the conversion for one
part and lift it over a slice. Changing either id to `i32` loses this
structural proof even when the offsets still agree. A separate value proof
can express a more general change. `Vec::coerce_inner` also needs the
exclusive allocation rule. The shared proof alone cannot change an owner.

A different problem arises with `struct Event { code: u8, history: Nat }`.
The byte 7 may describe either event 7 with no history or event 7 after a
million prior events. A caller that knows the history should be able to
supply it. An archive that never stored it cannot promise to recover it.

## Design

### What a programmer writes

New names in this section are proposed members of `foundation::mem`.
Existing logical arguments, `needs` proofs and snapshot constructors suffice.

```proverb
fn reinterpret<A: ?Discard + ?Send, B: ?Discard + ?Send>(x: A, y: Snap<B>)
    -> (z: B)
    needs(@(reinterprets<A, B>(snap!(x), y)))
    gives(@(snap!(z) === y));

#[repr(transparent)]
struct Percent { n: u8, ok: @(n <= 100) }

fn percent(n: u8) -> Percent
    needs(h: @(n <= 100))
{
    let y: Snap<Percent> = Percent { n: snap!(n), ok: h };
    reinterpret(n, y)
}

fn convert<A: ?Discard + ?Send, B: ?Discard + ?Send>(
    x: A, y: Snap<B>, h: @(reinterprets<A, B>(snap!(x), y))
) -> (z: B)
    gives(@(snap!(z) === y))
{
    reinterpret(x, y)
}
```

The other operations follow the same pattern. `x` keeps its place, and the
result is known through the snapshot or the maps that the caller gave.

| Operation | Use |
|---|---|
| `reinterpret(x, y)` | Move `x` to the value `y` of another type. |
| `view_as(&x, y)` | Borrow `x` as `y`. |
| `view_mut_with(&mut x, read, write)` | Borrow `x` exclusively. `write` says which owner each replacement leaves behind. |
| `view_mut_from(&mut x, start, write)` | The same without a `read` for every owner, such as for a slot known to be full. |
| `view_mut_as(&mut x, field_lens<A, B>())` | Borrow a transparent record exclusively as its one payload. |
| `coerce_with`, `coerce_ref_with` | Move or borrow by a pair of maps that undo each other. |
| `map_slice`, `slice_image` | Give the target of a borrowed slice, one element at a time. |
| `map_array`, `array_images` | The same for an array. |

`coerce`, `coerce_ref` and `coerce_mut` stay the everyday calls. For two
visible records the compiler writes the maps itself, one field at a time,
and calls these library functions. For a transparent newtype, a regrouped
array or generic code they keep the rules of RFC 0111.

In `percent` the target literal itself requires the bound. A caller can get
it from a branch or a theorem. In `convert` the programmer supplies the
proof `h` explicitly. Ordinary proof lookup can use it. Only `x` exists at
runtime. A by-value operation can still involve a move or ABI copy.

For a private `Percent`, its author can instead export a theorem that
produces the witness and its proof given a byte and a bound. Exporting a
function that happens to return `Snap<Percent>` alone is insufficient.
The distinction protects constructors even for an empty token or a wrapper
with no physical secret. A caller may use a proved public conversion
without inspecting private fields.

### What has to be proved

First require fitting layouts on this target, recursively including inactive
payloads. For instance, `[u8; usize::MAX]` has an empty byte list in logic.
Using that list as the image of every such snapshot would collapse distinct
values by uniqueness. Generic proofs must carry the guard. Built runtime
values already have it. For typed snapshots `x` and `y` of equal extent, require

```text
Every image m decoded as x with x's record
also decodes as y with y's record.

protected(A, x) = protected(B, y)
```

The first line quantifies over live storage, including inactive bytes and
pointer fragments. It is directional. The second compares **ordered typed
occurrences**, including zero-size duties and multiplicity. The compiler
supplies both interpretations. Programmers prove facts about them. There
is no user implementation of the primitive, unchecked cast, layout axiom or
trusted validator.

### Five local rules

A piece says how many bytes it covers, what it requires of them at a
given offset and which obligations it carries in order. The checker
certifies a description of **one** endpoint at a time. The proof library
combines these descriptions. A proof for a child can come from the
caller, including a theorem whose private implementation is hidden.

| Step | Premise and conclusion |
|---|---|
| Identity | The same snapshot at the same exact type passes intact. This works for an unknown `T`, a private enum or a loan without knowing its size or opening it. |
| Fields | Use a visible fixed layout on each side. Join proofs of adjacent pieces in order. Equal prefix widths place the next fields at the same offset. Account for gaps and final extent. |
| Elements | Supply the same count and a proof at every corresponding index. Preserve the count at stride zero. Check element layouts even when the count is zero. |
| Pure field | Add, remove or change an erased field with no duties. Construct its typed witness, including required proofs, on the target side. |
| Padding | Forget initialized data into a gap of the same width. Never forget a protected part or read data from a hole. |

Proofs compose through the **same** intermediate snapshot, with a fitting
intermediate layout. A generic proof has to establish target fit from
source fit, so the first step supplies that intermediate guard. A generic
identity stands for the law at every fitting instantiation. It implies neither that the type fits nor that it has no
obligations. The checker can establish equal offsets symbolically for the
same sequence of field layouts and the same alignment directive.

As a test, put an arbitrary `T` before a `u32` in two records. Identity
on `T` proves that the next alignment calculation has the same input.
No bound on `T` and no conversion to bytes is needed. Replacing the
second field by a transparent, proof-free newtype needs a separate field
proof. Conversely, two logs `{ n: 7, h: 1 }` and `{ n: 7, h: 2 }` can
both project to 7. A structural `same_parts` proof would imply by
`parts_back` and `parts_one` that those logs are equal. Use a directional
view with a chosen result for that case, including for a slice.

Take the move of one record of the motivating example:

```proverb
fn change(x: Local) -> Wire {
    let y: Snap<Wire> = Wire { kind: snap!(x).kind, id: snap!(x).id };
    reinterpret(x, y)
}
```

Expand the two visible layouts, prove identity on `kind`, identity on the
gap and identity on `id`, then concatenate twice. Neither
struct carries a protected part. Replacing the target's `kind` by zero fails
for source kind 1. Inserting a target byte inside the gap fails on a source
with that byte uninitialized. Removing a source byte into target padding can
succeed. Such a move can lose information and has no automatic inverse.

The sequence of protected parts comes from typing and the ordinary ownership
rules. Its accounting law says that summing the contributions gives the
holdings of the ghost record. Equality of sums would lose a zero-stake duty
and could conflate different obligations. Every `impl Drop` and every
declared `!Discard` adds a nominal seal for the whole value, even when
empty. Its contents still contribute their original holdings.
Marks must be globally disjoint by kind and injective in the protected
payload. In particular a reference includes its scope, access mode and
referent identity down to the logical cell. A zero-size slot can share an
address with another slot. Keep a field that is a thread or effect marker,
such as `OneThread`, even when no stake is present. Unknown parameters cross intact.
The implementation must reject any constructor for which it cannot establish these facts. Keep the
existing [large record discipline](../decisions/ghost-records-hold-dyn.md).

### Layouts that hold a type parameter

Two layouts that the compiler can compute are compared directly. Generic
code can state the rest, with the names that RFC 0111 gives:

```proverb
fn send<A, B>(x: Local<A>, body: Snap<B>) -> Wire<B>
    needs(
        @(layout_size<A>() === layout_size<B>()),
        @(layout_align<A>() === layout_align<B>()),
        @(layout_fits<A>() ==> layout_fits<B>()),
        @(reinterprets<A, B>(snap!(x).body, body)),
    )
{
    let y: Snap<Wire<B>> = Wire { kind: snap!(x).kind, body: body, id: snap!(x).id };
    reinterpret(x, y)
}
```

The third line is needed because a type over the size limit has size zero
in a proof. The same three facts serve an array and a borrowed slice, such
as `&[Slot<T>]` as `&[T]` once every slot is known to be full.

### What `!Send` on the record itself means

A marker field can't be dropped by a conversion. A record that only declares
`#[derive(!Send)]` has no such field, and the proof checker doesn't see the
declaration. Code that sees all its fields can turn it into another record
with the same fields, by `reinterpret` or by building that record. An author
who wants to prevent this keeps a field private or adds a marker field.

### How many elements a view has

A view of a slice keeps its number of elements. When the elements have
bytes, the length in bytes decides it. When they have none, or the size is
unknown, both element types must hold equally many parts. The count goes
through arrays and every transparent field. An array of length 0 ends the
count and is one part. So does an unknown type, which must be the same on
both sides. A union with one payload of one field, such as `Slot<T>`,
counts as that payload.

### Loans and restoration

A shared `view_as(x, y)` proves the same relation for the borrowed value
plus the actual range, address alignment and permission to read it. It
observes the original record without retagging the cell. A proof for a
value at an aligned destination is insufficient at an odd source address.

```proverb
fn edit(p: &mut Percent) -> &mut u8 {
    view_mut_as(&mut p, field_lens<Percent, u8>())  // reject, 101 can be written
}
```

For a mutable loan we must explain every write the borrower can legally
make. Use a logical lens with a source domain, getter and total setter.
The getter preserves exactly the image mask and protected sequence. The
setter restores a valid owner inside the domain, reads back exactly the
replacement, leaves the owner unchanged on a no-op and makes the last
replacement decisive. See the three equations in the proposed chapter.
The source domain can be restricted by the entry check. The target ranges
over **all** legal values at the issued place with its fixed metadata.
For example, flattening a slice of three pairs of units gives six
slots. A single unit occupies just as many bytes as those six units.
A replacement of length one would have no inverse partition. The loan
keeps the count six and restores the three pairs. Its metadata comes
from the runtime source length and the constant two, with a proved
bound. A checked `u8` can be
lent as a `Percent`. The reverse loan above fails.

For an owner with history `h`, a view may hide `h` and keep it unchanged.
A more informative example exposes `h / 2` and writes back
`2 * replacement + h % 2`. Always exposing zero works for an immutable
view and fails readback after writing one. Logical arguments in setters
never run at runtime. They must use only information available in the
proof context and prove the restored invariants.

Compose lenses through nested exclusive loans. A field write decomposes
the view into left context, the field and right context. Only the field
range changes physically. The caller supplies the incoming field's
resources and receives the displaced field's resources. The other fields
stay framed. This proof covers completed replacements. A move out of a field or an
edit that makes a dependent field stale temporarily opens the target.
Suspend the parent, account for each field and check dependencies on close.
Apply the setter only to whole values. Before lending an ordinary `&mut B`,
prove the full open-place protocol for `B` whenever applicable. Likewise,
a typed reborrow or a call to `with_cell` must preserve the original
identity and restore the parent's record. The Lean model proves these for
whole values. An open value stays suspended until it is whole again.
A split additionally needs disjoint protected occurrences,
including for zero-size fields. Types with unstable shared access or
address-sensitive invariants stay opaque without a separate access rule.

### Shared witnesses and agreement

Let `x` point at an event with history zero. A shared view can describe
its bytes with history one. Two such reads may disagree on history
without disagreeing on storage. If both implied the stored value, the
uniqueness of a cell's record would prove zero equals one.

[The Lean check](../../spikes/representation-proofs/Histories.lean)
exhibits a concrete heap and refutes unrestricted promotion even at a
single type. For a same-type view of an existing observation the second
witness agrees with that observation exactly when the ghost records
agree. This equivalence never supplies a missing permission. The shared
rule applies through generic functions, escapes and nested reborrows.
Keep the projection with each copied reference handle. A typed grant for
the original cell requires its exact type, snapshot and original permission.
The shared result promises the projected snapshot at the accessor yield.

### Which rules can move into libraries?

| Current operation | Common proof and additional premise |
|---|---|
| `coerce`, `coerce_ref`, `coerce_mut` | Identical typed parts give the proof without inspecting their bits. `takes` supplies the target. `returns` supplies restoration at reachable extents. Keep the stronger result and the familiar inference. |
| `IntoBytes` | Every value has a complete initialized data image and no protected obligations to shed. |
| `TryFromBytes` | A validator proves a witness on success. A complete validator also proves that rejection rules out witnesses. |
| `FromBytes`, `zeroed` | Prove a witness for every fitting input or for the all-zero input respectively. Preserve the existing uniqueness contracts when using those APIs. |
| `transmute`, `view` and their checked forms | Compose output and input proofs for the same data. For mutable access additionally prove restoration. |
| `align_to` and slice casts | Split a live loan, prove count, address, bounds, per-element validity and any necessary disjointness. |
| `coerce_inner`, `recast` | Consume the exclusive grant. Prove separate live and allocation extents, spare storage, allocator and alignment obligations. Keep count metadata for zero-size parts. |

This table is the migration target. Preserve the public names, types,
contracts, derivation requirements, caller visibility and failure behavior
of chapter 111. The explicit proof route permits constructing a visible
value without a byte derive. It cannot establish a blanket byte class or
give an outsider access to a private field. Deriving a byte class continues
to opt into its universal contract. The Rust survey measures coverage of
the combined API. None of its direct cases requires this proposal.

### What was built

The branch of PR 994 holds the build, so the text above describes working
code. It went in this order:

1. The compiler has five local rules for an image in place of one rule for
   whole flat records. The library combines them.
2. The rule that matched two records field by field is gone from both
   checkers. The compiler proposes the two maps, the library supplies
   the lemmas, and the checker replays every step.
3. One table says for each kind of type whether it is plain data, erased,
   kept whole or refused. Both checkers have it, and a new kind of type
   doesn't compile until it has an entry.

Compile time, on one thread with release builds. An ordinary program is
compared with main, and `coerce` with the build of RFC 0111 alone in PR 914:

| Program | Before | After |
|---|---:|---:|
| 1,000 functions without a conversion | 184 ms | 197 ms |
| 8,000 functions without a conversion | 1,324 ms | 1,357 ms |
| A later check through a running daemon | 6.5 ms | 6.7 ms |
| std from scratch | 6.43 s | 7.14 s |
| Proof checking, 1,000 `coerce` calls on arrays of one length | 34 ms | 55 ms |
| Proof checking, 1,000 `coerce` calls on arrays of 1,000 lengths | 81 ms | 136 ms |

About 13 ms of the first row is the fixed cost of loading a larger library
into a new daemon, and std takes 11% longer because it has more code. The
array rows are a real slowdown, at up to 55 microseconds for each call. A profile shows the time spread over checking
the proof arguments, without one place to fix. The
[method and limits](../../spikes/representation-proofs/compile_time.md#against-main-and-pr-914-2026-12-31)
are recorded with the script.

### What comes later

These programs have a sound conversion and are still refused with P0312.
Each needs more library lemmas and no new rule.

| Shape | Today |
|---|---|
| `&mut [Local]` as `&mut [Wire]` | Convert one element at a time. |
| `[[Local; 2]; 3]` as `[[Wire; 2]; 3]`, by value or borrowed | Convert one row at a time, or borrow it as a slice of rows. |
| The contents of `Box<Local, A>` or `Vec<Local, A>` | Newtypes work through `coerce_inner`. Records with the same fields do not. |

These stay refused, since each needs a protocol of its own: longer
lifetimes, shared owners such as `Arc`, atomics and pinned values, and a
borrow of a struct declared `!Discard`.

### How the pieces fit together

The `coerce` strategy preserves the exact-fact shortcut and ordered
fallback of `coerce.match`, including under binders and implications.
The private form of the consuming operation takes a logical result
predicate. The caller proves that a unique result satisfying it exists
and admits every source image with the same protected occurrences.
An explicit `reinterpret(x,y)` uses equality to `y`. A structural call
uses `same_parts`, and a byte call uses `reads`. The machine returns the
original representation and the checker records that predicate.

This formulation avoids depending on `choose`, which [RFC 0070](0070-inductive-propositions.md)
left unimplemented. The [checked Proverb example](../../spikes/representation-proofs/Witness.prvb)
uses `parts_one` and `reads_one` and matches an existential only to prove
another proposition. Its transport and existence premises still need
proofs for the corresponding layouts. Neither proof may determine a
runtime count.

The compiler supplies target layout and the ordered protected parts of
each type. It checks projection and construction rights in the **caller**
and binds those facts to that declaration and its actual type arguments.
The library receives just the permitted evidence. Its own module cannot
see the caller's private declarations, and changing imports must invalidate
any cached proof that depended on them. Ordinary facts can cross a module
boundary only through a checked theorem with its stated premises.

The kernel checks proof terms, including those submitted directly as Core.
The machine consumes ownership for `reinterpret`, creates or restores loans
for `view_as` and `view_mut_as`, and transitions an exclusive block. These
operations change the state tracked by the checker. Ordinary logical code
cannot perform them. The compiler also retains target lowering and the
enforcement of ordinary linear, lifetime and access rules. No library
strategy can turn a failed visibility check into a premise.

The signatures above are checked functions of Foundation over three
trusted ones: `move_image`, `project_image` and `edit_image`, for a move, a
shared loan and an exclusive loan. The `trusted.transmute` row of
[the trust ledger](../TRUST.md) lists them, together with the rule that
introduces `reinterprets` in the caller's scope and the laws
`structural_move` and `structural_returns`. The three `coerce` methods are
ordinary checked code over them.

The machine proof is conditional. Each endpoint needs a correct decoder
and a faithful translation of its holdings. In particular `WellFormed`
requires that raw data and pure fields have no extra duties. The record
translation constructs such fields with a trivial duty payload. This does
not prove the classification for every future type. Recheck `?Send`,
`Current<t>`, atomics, shared owners and every claim-producing shared
accessor whenever one of them changes.

Retain the byte classes, derives and existing `check` forms as they are.
No new field annotation is required. A user may write an ordinary checked
function, branch on `n <= 100` and call `percent` on success. The runtime
test need only prove what its contract claims. Logical data may come from
a parameter, a specified default, a proved computation, or additional wire
data. An arbitrary proposition need not be executable. Validity expressed as
existence alone gives neither a unique history nor a deterministic decoding
API. A lossless codec must prove its own round trip.

`same_type` still tests actual type identity. A common union read must work
for every possible active alternative. Pointer addresses and tag arithmetic
supply no permission. The common relation proves none of these independent
premises by itself.

### What the Lean experiment establishes

The [proof ledger](../../spikes/representation-proofs/README.md) records
the exact model revision and reproduction steps. The experiment is
disposable evidence. The proposed rules above stand on their own.

| Milestone | Result | Limit |
|---|---|---|
| M1, relation | Recovered the old image condition with equal ghost records. Proved composition, target typing, holdings preservation, framed moves and shared observation. | A caller must possess the source and the appropriate loan. |
| M2, representation | Constructed a machine from compositional layouts, with a partial decoder and an independent accounting law. Proved equivalence of the mask proof and machine relation. | A source-type translation still has to classify every protected effect, certify layouts and respect visibility. |
| M3, existing APIs | Derived structural coercion for the existing shape algebra from nominal leaf laws, including unsized counts. Derived byte proofs and the checked mutable case under explicit hypotheses. | This is semantic recovery in the model. Feature-by-feature compiler equivalence remains a build gate. |
| M4, execution | Proved nested and repeated edits, a physical field write with incoming and outgoing resources under a heap invariant, exclusive whole-cell retyping and capacity arithmetic. | Sequential model, one exclusive root cell for the generalized heap step. Existing same-record repartition is separate. No general multi-cell ghost rewrite, open-place simulation or concurrency theorem. |

The experiment also refutes a tempting shortcut. Equal canonical encodings
and ghost records, even with the current structural encoding laws, need
not imply acceptance of every live image. The counterexample concerns the sufficiency of the proof premises.
It establishes no compiler bug. The
compositional construction closes it for the modeled layouts.

### Independent audit of Rust practice

The [source audit](../../spikes/representation-proofs/audit/README.md)
examines 86 selected sites across 48 pinned releases. Of these, 33 fit a
direct proof, 10 add a copy or owner operation, 17 require a separate
protocol, 22 expose gaps and four are controls. These are manually
classified examples with family-level proofs. They give no prevalence
estimate or assurance that a particular Rust crate is sound.

A bytemuck-style checked slice needs size, alignment, valid elements and
write closure. A bounded unaligned read can copy without ever making a
misaligned reference. An rkyv-style root can use a validated shared view.
Two buffers with identical root bytes can disagree about the presence of a
relative target. The traversal has to prove its own range and alias facts.

The design cannot justify **all** sampled operations. Recovering an erased
lifetime requires a live owner and loan protocol. Rc and Arc need a shared
control block and last-drop invariant. Atomic publication, pin projection,
custom wide pointers, dynamic symbols and SIMD additionally require their
own semantic or ABI contracts. Keep those obligations separate. Reject
unjustified lifetime extension, permission synthesis and destructor loss.

## Rules

| Rule | Examples |
|---|---|
| `reprchange.authority` | `litmus-packages/representation-change/seal.accept.json`, `litmus-packages/representation-change/seal.reject.json`, `litmus-packages/representation-change/open-field.accept.json`, `litmus-packages/representation-change/open-field.reject.json`, `litmus-packages/representation-change/slot-slice.accept.json`, `litmus-packages/representation-change/slot-slice.reject.json` |
| `reprchange.borrow` | `litmus-packages/representation-change/alignment.accept.json`, `litmus-packages/representation-change/alignment.reject.json` |
| `reprchange.derived` | `litmus-packages/representation-change/percent.accept.json`, `litmus-packages/representation-change/percent.reject.json`, `litmus-packages/representation-change/regroup.accept.json`, `litmus-packages/representation-change/regroup.reject.json`, `litmus-packages/representation-change/headers.accept.json`, `litmus-packages/representation-change/headers.reject.json`, `litmus-packages/representation-change/nested-nanos.accept.json`, `litmus-packages/representation-change/nested-nanos.reject.json` |
| `reprchange.image` | `litmus-packages/representation-change/padded.accept.json`, `litmus-packages/representation-change/padded.reject.json` |
| `reprchange.owner` | `litmus-packages/representation-change/spare.accept.json`, `litmus-packages/representation-change/spare.reject.json` |
| `reprchange.parts` | `litmus-packages/representation-change/history.accept.json`, `litmus-packages/representation-change/history.reject.json`, `litmus-packages/representation-change/ticket.accept.json`, `litmus-packages/representation-change/ticket.reject.json`, `litmus-packages/representation-change/owner-field.accept.json`, `litmus-packages/representation-change/owner-field.reject.json` |
| `reprchange.shared` | `litmus-packages/representation-change/agreement.accept.json`, `litmus-packages/representation-change/agreement.reject.json` |
| `reprchange.write` | `litmus-packages/representation-change/mutable.accept.json`, `litmus-packages/representation-change/mutable.reject.json`, `litmus-packages/representation-change/own-setter.accept.json`, `litmus-packages/representation-change/own-setter.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Add a sealed predicate, explicit operations and logical lens certificates. Retain the chapter 111 names and bounds. |
| Contracts, logic and proofs | Witnesses and helper theorems are ordinary checked terms. Only complete validators owe the converse. |
| Ownership and permissions | Preserve ordered obligations. Consume once, reborrow, or exchange exclusive grants according to the operation. |
| Erasure and runtime behavior | Erase witnesses and setters. Only actual tests, metadata computations, copies and writes execute. |
| Modules, compilation and caching | Respect field visibility and exported theorems. Key certificates on target layout, type definition, protected classification and imported proof dependencies. |
| C interoperability | A fixed C layout exposes offsets. It supplies no external lifetime, ABI for a call, initialization or provenance. |
| Diagnostics | Report the first missing image, private constructor, protected occurrence, alignment, restoration or capacity premise. Use P0312 for an unmet proof obligation and show the missing premise. |
| Trust model and Lean model | Keep the trusted surface fixed. A later build must justify the translation and all instruction effects against the production model. |

## Alternatives

A new compiler row for visible `repr(C)` records would cover the opening
example with no new public names. It would leave matching policy in the
kernel and give no route for a caller to supply different pure logical
data. The library lemma retains the same convenient call for this case.


Keep RFC 0111 alone. This preserves current implementation cost and
excludes direct padded conversions. Requiring equal ghost records loses
explicit histories and refinements. Arbitrary user-provided decoders or an
unchecked trait would let a library assert away its own obligations.
A single bidirectional bit equality would also lose safe one-way moves.
Removing `coerce` or the byte classes now would discard useful contracts
and make simple cases more verbose.

## Prior art

[Rust transmute](https://doc.rust-lang.org/std/mem/fn.transmute.html)
requires validity on both sides and warns that padding need not be preserved.
[bytemuck](https://docs.rs/bytemuck/) and
[zerocopy](https://docs.rs/zerocopy/) separate classes of data and checked
operations. [rkyv](https://docs.rs/rkyv/) validates archived graphs.
[Well-behaved lenses](https://doi.org/10.1145/1232420.1232424) motivate the
restoration laws. The proposed rule additionally preserves each protected
occurrence and the actual set of storage images.

## Unresolved questions

None. Nikhil decides on the [issue](../../issues/proof-directed-reinterpretation.md),
where option 2 is this RFC. Removing an operation of RFC 0111, or adding a
protocol for one of the shapes that stay refused, needs a decision of its own.

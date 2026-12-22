# Prove adjacent slice loans and range contents

- **Kind:** task
- **Status:** open
- **Blocks:** exclusive split accessors in std::slice
- **Rules:** `fn.accessor.one`, `fn.accessor.restore`, `types.slice`

## Task

The following reduced example on bef754b reports P0307 for the returned
places. It is a compiler probe, omitting the public content guarantees.

```
fn split_at_mut<T: ?Discard>(s: &mut [T], mid: usize) -> (&mut [T], &mut [T])
    needs(@(mid <= s.len()))
{
    (s[..mid], s[mid..])
}
```

Prove disjointness of adjacent half-open ranges, including empty ranges at
either end. Keep rejecting actual overlap and parent access during exclusive
loans. Verify that after writes to both parts and the end of both loans the
parent contains exactly the two final parts in order.

The shared version also needs a way to state the contents. A named pair
of shared results with `gives(@(left === s[..mid]), @(right === s[mid..]))`
currently reports P0300 during elaboration of the first range. Cover the
logical range expressions and reject a contract that exchanges the halves.
Use the same element model as array indexing. No heap operations are needed.

## Log

### 2026-12-21
Reproduced both diagnostics with the source checker while adding the first
shared slice accessors.

### 2026-12-21

Shared half-open range models now check. The compiler tests exercise
adjacent mutable results with exact entry contents, reject overlapping
results and check writes through both parts of a nested view at runtime.
The remaining blocker is proving restoration when those loans end.

The source checker rejects `final!(a)` for an exclusive component of a
named pair. Core's range write in `with_part` still has no representation.
Support final snapshots of individual exclusive results, preserve both
slice lengths, and model the splice in Lean and Core. Check that swapping
the final halves or changing any element outside the loan fails. Keep
`split_at_mut` out of the public module until these checks pass.

### 2026-12-21

The restoration branch projects the individual final results and checks
the parent's complete model against two bounded writes. The Lean length
theorem covers arbitrary replacements. In the public signatures each
replacement is the final value of the corresponding loan. The library
tests compare the backing array with Rust after nested loans end.

Remaining work for clients is to prove arithmetic facts about the two
view lengths directly from the range models and to support arbitrary
disjoint selections. The public split does not assume either theorem.

### 2026-12-21 — single views and disjoint indices

A caller can keep multiple shared range descriptors alive across calls
and reborrow a returned mutable range. The integration test writes
through a second range and checks both neighbors on release. The
compiler still needs explicit length guards at several call sites. For
example, the equality of the returned view with `s[lo..hi]` does not
by itself discharge every bound on the result.

The following remains P0307. The order gives distinct indices, but
the rule for coexisting results only handles unconditional separation
and the special adjacent cases. Call-site evidence for two arguments
does not carry over to a return. Extending this needs a checked
separation proof in the rule for yielding places.

```
fn pair_mut<T: ?Discard>(s: &mut [T], i: usize, j: usize) -> (x: &mut T, y: &mut T)
    needs(@(i < j && j < s.len()))
    gives(@(x === s[i]), @(y === s[j]),
          @(final!(s) === s.update(i, final!(x)).update(j, final!(y))))
{
    (s[i], s[j])
}
```

### 2026-12-21 — quantified scans and reads after writes

The binder walk now preserves the proofs inside a quantified goal.
The first-match scan keeps the fact that all earlier elements differ
from the key. The pattern scan keeps agreement at every earlier index.
Callers can use the returned counts to justify borrowed ranges. The
circumfix operation additionally requires the two matches to be disjoint.

Two smaller cases still report P0312 at the local proof binding. The
whole-slice update contract is available. To use it for a verified
`fill` loop we need to relate the updated model to both the newly written
element and the already proved prefix.

```
fn same(s: &mut [u32], i: usize, value: u32) needs(@(i < s.len())) {
    s[i] = value;
    let written: @(s[i] === value) = _;
}

fn earlier(s: &mut [u32], i: usize, j: usize, value: u32)
    needs(@(j < i), @(i < s.len()))
{
    let saved = s[j];
    s[i] = value;
    let kept: @(s[j] === saved) = _;
}
```

A separate source limitation is P0300 for `final!(s).len()` in a
postcondition. The existing splice and update contracts still express
whole-slice restoration without that notation.

### 2026-12-21 — proving reads after a write

Both P0312 examples above now check. The Lean list lemmas cover a read
at the write index and a read at a provably different index. The latter
requires a proof of inequality. Knowing only that both indices are in
bounds does not establish preservation. The compiler transports the
read bound through length preservation and can instantiate an earlier
bounded prefix fact at the index being read. Core checks the resulting
proof terms.

A guarantee can now use `final!(s).len()` and index the final slice.
State the length equality before an indexed guarantee when the index
was proved in bounds on entry. The public contracts for `set`, `replace`
and `swap` use this ordering. The `fill` and `copy_from_slice` loops
prove their full output pointwise. For copies the loop states the source
bound before the destination bound. Reversing those two premises in
the proof that extends the prefix still produced P0200 in a local probe.

Overlapping copies and in-place permutations still need proofs about
the original contents across successive writes. The separate problem
of returning disjoint element loans also remains open.

### Indexed element restoration at release

The slice-specific `at_mut` accessor now proves the selected value, length
and preservation of all other positions when the parent becomes usable
again. The proof concerns the value the borrower finally leaves there.
`set` and `replace` use the accessor. The generic `IndexMut` declaration
has no frame condition. Adding one for all unequal indices would require
an explicit non-aliasing law. Slice indexing currently takes the built-in
array and slice path in the type checker.

A client can return the whole quantified guarantee. Specializing it at
one index is a separate problem. In a probe, binding an accessor's final
proof using `let cell # (..., kept) = &mut ...` and calling `kept` after
release reported P0300. Binding the corresponding proof on an ordinary
`set` call also reported P0300 when applied. `at_mut_preserving<T, j>`
states this one consequence directly for a proved distinct logical
index. It yields no additional loan.

The concrete accessor still relies on the two checked list lemmas for
the built-in write. Moving them to source requires a checked connection
between a source operation on models and Core's update of snapshots.
`Index::index_value` also currently requires a total result without
in-bounds evidence. An empty slice cannot provide an arbitrary element
model there. A general trait implementation needs a way to state the
observation only on valid indices.

### Bounded observations and independent indexing

`Index::index_value` now consumes a proof of `in_bounds`. The returning
accessors name their bounds in `gives` so later guarantees can use them.
`IndexMut` relates the loan to the selected cell at entry and release.
`IndependentIndexMut` additionally preserves one watched index, supplied
by shared reference. Different keys can name the same cell in an ordinary
`IndexMut` implementation.

The declarations and generic logical reads check. This does not yet
make `[T]` a trait implementation. A concrete single-field wrapper
restating its trait contract hit P0300 in the accessor adapter in
`from_typed/restate.rs`. A generic slice implementation hit P0300
resolving `Self::in_bounds` inside `index_value`. A generic forwarding
call to `index_mut_preserving` with the bounds and inequality in
`needs` failed to discharge the call (P0312).

For a real write, `s[i] = x` proves `final!(s) === s.update(i, x)`.
The latter operation applies Core's `List.modify` to element snapshots
before mapping to models. A recursive source function on `List<ModelOf<T>>`
does not compute to that term. Even for `u32`, equating the two updates
by a hole fails (P0312), and `unfold!(s.update(i, x))` is unsupported
(P0300). A replacement for the two read lemmas must let source proofs
reason about the same update and read, including the mapping to models.
Adding the laws to a trait alone cannot discharge these obligations.

### Source proofs over actual snapshots

The list projection and the three operation bindings now give source
proofs access to Core's actual inputs. `modified_length`, `written` and
`kept` are proved in Proverb by recursion on the list. The slice client
copies a cell, performs a real write, and proves the two observations by
explicit calls. A separate negative test changes the index or the update.

Single-place trait adapters now transfer the loan. The Core signature
comparison includes result and release snapshots, including renamed
results. A concrete aliasing `Index` implementation and generic mutable
forwarding through a trait with a restated precondition check. The general
`IndexMut` example still needs evidence for the future value. The
[release evidence question](accessor-release-evidence.md) records that
boundary. The built-in path remains in use for slices.

### Explicit release evidence and element preservation

The two Core read lemmas are gone. Both accessors prove their read
guarantees with the standard list laws applied to the future snapshot.
The bulk operations also pass their proofs explicitly.

The element contract has one mutable method. The generic `forward`
client in `std/slice/check.py` uses only `T: IndexMut<I>`. Its return type
qualifies the inherited output as `<T as Index<I>>::Output`. It borrows
the unit token from the caller so the hold can pass through the return.
An isolated logic function using `ModelOf<T::Output>` still needs the
direct `Index<I>` bound to resolve the associated type (P0203). Using
`ModelOf<<T as Index<I>>::Output>` there instead reaches P0300. This is
a limitation of standalone generic logic declarations. The runtime
forwarder proves the universal guarantees with just the one bound.

### 2026-12-21 — inherited observations and built-in indexing

The standalone logic observer now uses only `T: IndexMut<I>`. Both
`T::Output` and `<T as Index<I>>::Output` resolve. The compiler supplies
the instantiated supertrait evidence at definitions and calls.

The read and preservation proofs in std still start with an actual place.
Routing `s[i]` through `Index::index` and implementing that method with
`at` would recurse because `at` itself uses `s[i]`. A checked route to the
Core element projection must remain. Overlapping ranges need separate
handling because unequal ranges may share writable elements.

A fixed-size array trait method returning `self[0]` checked. An
`impl<T: Copy, const N: usize> Index<usize> for [T; N]` probe reached
P0300 on const parameters. For `[T]`, the probe defined validity by
`i < length(v)` on the list of element models. In the branch
`i >= self.len()`, unfolding validity alone did not prove the negation
required by `Assurance::fail` (P0312). The accessor proofs use a list
of snapshots. A full implementation needs checked correspondence of
length and reads through the element model, including after release.

### 2026-12-21 — element projection and the slice model

The std-only place `s.project_element(i)` elaborates to the checked
element place. The projection adds no facts. The list map underlying
the slice model is available as a checked definition. Proverb proves
its length and read laws recursively. The slice implementations use
them on the initial and restored lists, including the proof for an
arbitrary distinct position. `index_bound` exposes the conversion
from an ordinary length proof without requiring the caller to unfold
an implementation member. The private helper trait keeps the opening
within an implementation for the same receiver.

The checked slice implementations take `T: Discard` as required by
`Index::Output`. Bracket lowering is unchanged. The direct call test
uses a mutable view of an array, followed by a fresh shared view.

Open work for direct array implementations includes representation of
a bound length in implementation heads, matching and substitution of
that length in trait evidence, and carrying it through specialization.
The query parameter encoder rejects const parameters and an array of
unknown length has no identity for the parameter in the compact type.
Even the free function
`fn view<T, const N: usize>(a: &[T; N]) -> &[T] { &a[..] }` reaches
P0300 on the omitted endpoint. A fixed array runtime `self.len()`
in an accessor reached P0907 on `core.check.len`. A full view also
needs correspondence between its snapshot and the array snapshot.
Treating unknown lengths as equal would lose a type distinction.

### 2026-12-21

Direct array receivers now carry a const usize length through trait
selection, checking and erasure. A length in a receiver is rigid in
the method body. A caller supplies its concrete value through the
receiver type. Both the empty array and multiple lengths of one
element type exercise this path.

The array implementations of Index and IndexMut use the checked
element projection. The snapshot pair supplies the additional equality
needed to transfer the physical bound to the list of snapshots. The
list projection, write and preservation proofs are shared with slices.
There is no new trusted function.

A bracket on a generic Index or IndexMut bound selects an accessor.
Concrete array and slice element places still have stronger facts than
the abstract accessor contract. In particular, the exact snapshot
modification and the disjoint loans in split_at_mut must survive a
change to dispatch. An unconditional replacement with a call that
borrows the entire receiver cannot preserve those loans. The public
trait also assumes a discardable output while slice traversal accepts
elements without that bound.

### 2026-12-21 — element loans through std accessors

Runtime element brackets now select Index or IndexMut, including on
arrays and slices with non-discardable elements. The selected std
implementation must return the same element loan on the in-bounds
path. Elaboration checks this on the typed body before specializing
the call. A changed implementation with an extra runtime statement
fails that check. Core still checks the physical bound, freezes the
index and restores the precise parent snapshot.

A pair of returned elements can discharge the existing PlaceSep
obligation with a proof in scope. Both the Rust and Lean checkers
check the proof against the actual projected indices. No new trusted
operation or list lemma is involved. Range views and logical reads
continue to use their own rules.

### 2026-12-21 — Exact lengths and array projections

The slice library can now derive the length of a bounded range from the
existing recursive List.take and List.drop definitions. A cut splits the
loan into a prefix and suffix with exact lengths. Both parts have checked
write-back contracts.

A borrowed array still requires a checked projection from a range whose
length equals the const parameter. Core currently types the range as a
slice. The C backend represents it with a descriptor and uses an inline
data field for arrays. The projection must preserve the original storage,
provenance and release path on all backends. Reinterpreting the element
pointer as an array wrapper or copying to temporary storage would leave
those obligations unresolved.

### 2026-12-21, named array views

A full array range works directly as `&a[..]` or `&mut a[..]`. Two
issues remain when moving the same expressions behind named accessors.

```
impl<T: ?Discard, const N: usize> [T; N] {
    fn as_slice(&self) -> (s: &[T])
        gives(@(s === self[..]))
    {
        self[..]
    }

    fn as_mut_slice(&mut self) -> (s: &mut [T])
        gives(@(s === self[..]), @(final!(self)[..] === final!(s)))
    {
        self[..]
    }
}
```

The shared declaration alone checks. The second guarantee of the mutable
declaration reports P0312. A client calling these methods on a two-element
array reports P0300 during elaboration. A free generic accessor called on
the same array reports P0200 during inference of the length. The caller
should retain the same range identity and write-back proof as the direct
expression, including for length zero.

### Ordering, permutation and interval proofs

The sort implementations prove length and preservation of every
swap-invariant predicate on element snapshots. A call that overwrites
a cell with a constant instead is rejected. The comparator can return
any sequence of answers without compromising those guarantees.

The comparison interface still needs a logical order. `PartialOrd::le`
gives no fact about the models. The result of `Ord::cmp` constrains
equality, leaving the direction unspecified. For example, the generic
postcondition below reports P0300 at the comparison.

```
fn pair<T: PartialOrd>(s: &[T]) -> (ok: bool)
    needs(@(2 <= s.len()))
    gives(@(ok <==> s[0] <= s[1]))
{
    s[0] <= s[1]
}
```

A proof of sortedness needs an order on the model and evidence linking
each comparison result to it. To prove absence and insertion positions,
the search also needs a sorted-input witness and transitivity across
each discarded half. Stateful predicates and key extractors need their
own correspondence to logical functions. No such laws are assumed by
the current bounds or permutation proofs.

Selection has a separate loan issue. Returning
`(s[..i], s[i], s[i + 1..])` from an exclusive accessor under
`i < s.len()` reports P0307. The disjointness check must relate the
middle element and the lower bound of the right slice before the three
mutable results can be returned together.

### Direct array lengths at function calls

A free function can now infer a length from a direct array argument,
check later arguments against it and return an array place with that
length. A caller may also name the length explicitly or forward its own
const parameter. The callee's binder position and the caller's binder
position can differ.

```
fn same<T: ?Discard, const N: usize>(a: &[T; N]) -> &[T; N] { a }

fn forward<const M: usize>(a: &[u32; M]) -> &[u32; M] { same(&a) }
```

Core checks the logical argument and substitutes its literal or variable
when checking the parameter and result types. Erasure includes each
distinct length used by a direct array parameter in the instance key.
This applies even when the function has no type parameter.

The initial free-function implementation used a natural in Core.
Reading it as a runtime range endpoint failed `core.check.len` because
the bound on `usize` was missing. The named views below carry the
same checked word through both kinds of calls. Nested array inference
and arithmetic on const arguments remain separate work.

### Named full-array loans

Method lookup now considers inherent array and slice methods. A direct
array receiver carries its checked word length, so both methods use the
ordinary full-range expression. The mutable method states restoration as
`final!(self) === self.splice(0, self.len(), final!(s))`. This is the
same range write that Core performs on release. The shared and mutable
caller proofs in `std/array/client.prvb.in` check the contracts again
outside the defining module. Returning a mutable view while promising
the array is unchanged fails with P0312.

The two operations return slices. Going in the other direction, from a
slice of proved length to an array place, still needs layout-preserving
projection support.

A free length and a receiver length both elaborate to a checked
`usize` snapshot. A mention of `N` in a proposition reads its natural
model. A forwarded call passes the snapshot, retaining the width proof.
The array snapshot size and `take_length` prove that each view has the
original length. The generic callers exercise these guarantees without
asserting a length at the call site.

### Mixed and nonadjacent loans

The accessor rule checks separation evidence in the logical context.
For the prefix and suffix of `split_element_mut`, the gap follows from
`i <= i + 1`. Supplying the full disjunction with `prove!` lets the
existing rule check this pair as well as the two adjacent pairs. The
same argument applies at two ordered cuts. For independent elements or
ranges, callers supply pairwise facts in the accessor's needs. A caller
can write through three loans and prove the three updates on release.

Logical splices now accept ranges as replacements and check their
bounds separately. The specification of a split describes the parent
in terms of all three final results. For a client that edits only the
pivot, automatically replacing the two released views with the original
ranges in this equation still fails with P0312. The range equations on
element models do not establish equality of snapshots in general.

The six accessors have a fixed number of results. A dynamically
sized collection of separate loans still needs a representation with
its own release contract.

### Moving an element through a loan

`replace` uses the move and reinitialization rule from RFC 0067.
The old value leaves the cell once. The new value fills it before the
exclusive loan ends. The public contract still gives the old element,
the full update, the preserved length, the written cell and every
unaffected cell.

A caller reading a record field after replacement exposed a separate
problem in proof search. When comparing constructors, reducing the
head of an open sum can expose a successor with a smaller sum beneath
it. Recursing on those new terms made the depth depend on the value
of a machine bound. Reducing application children first limits the
traversal to the input expression. The kernel checks the same proofs.

The exchange loop in `swap_with_slice` takes snapshots of both old
values for the proof. It moves the values through two exclusive element
loans, releases both loans, then reuses the prefix and suffix proofs.
Neither element needs to implement `Copy` or `Discard`.

### Moving two elements of one slice

The two-index accessor now exposes both entry snapshots and the exact
list of snapshots after release. For distinct indices, move the first
cell into a temporary, move the second into the first, and refill the
second from the temporary. Rewriting each final cell with the entry
snapshot of its partner connects the release equation to the caller's
swap contract. A model may discard information, so the proof works on
snapshots before projecting to element models.

Equal indices require no loans. The recursive list proof `restore_at`
establishes the whole-list identity for writing back the original cell.
Two applications justify the same public postcondition as the distinct
case. Reversal, rotations and sorting reuse the snapshot equation.
Key extraction through `Mapper` still takes its argument by value.

### Logical order on the element model

The five laws of `TotalOrder` are proved by the implementations for
`Nat`, `Int` and `bool`. A caller can use antisymmetry to recover the
same equivalence it writes with `==`. The model bound supplies the
equivalence operation inside the law. The caller must project it from
that same bound when the logical parameter is its own model.

This covers the logical side of the comparison. A proof about a runtime
branch still needs the direction of `Ord::cmp` on the corresponding
models. The current slice search and sorting contracts remain unchanged.

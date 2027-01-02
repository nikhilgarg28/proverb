# 258. Conversions as values

> **Proposed by [draft RFC 0258](../design/rfcs/0258-recast.md).**
> These are candidate rules for parts 1–7. The
> [decision issue](../issues/recast.md) lists the choices still open.
> Chapters 111, 187 and 217 remain in force. No new primitive is admitted here.

## One description for each endpoint

A description is about a well-typed snapshot at a particular target and
metadata. The compiler certifies each endpoint independently. Apply
`reprchange.image`'s recursive fit guards, including inactive alternatives,
zero repetitions and intermediate types. A non-fitting layout supplies no
image. Check the live extent and count against the target's limits.
Decomposition and construction require the authority of
`reprchange.authority`. A layout promise alone cannot reveal a private
field. A hidden or unknown leaf can pass intact, or its defining module
can export a proved conversion. A proof field must hold at its new indices.

r[recast.bytes]
`bytes<T>(x)` describes exactly the storage images of `x` at its extent,
one entry per byte, in increasing address order. A stored number or tag
contributes its target-order data bytes. Use the active payload. Use
`Pad` for gaps, tail padding and unused storage, with no constraint on
initialization. Place visible fixed fields at their offsets. Concatenate
elements in order at their stride, including each element's tail padding.
Pure erased fields contribute nothing. A pointer contributes `Ptr(loc, i)`
for each fragment in order, retaining the full logical location. A protected
reference or cell uses the descriptions below. A description neither
reads storage nor implies that its bytes can be read as integers.

For example, on a target with four-byte alignment for `u32`, the records
in the RFC's motivation have the following description. Here `u16_of`
packs two bytes in memory order, including on a big-endian target.

| Offset | Source | Target |
|---|---|---|
| 0, 1 | `a`, `b` | the two bytes of `u16_of(a,b)` |
| 2 | `c` | `y = c` |
| 3 | padding | padding |
| 4 through 7 | bytes of `d` | bytes of `z = d` |

r[recast.covers]
The library relation `covers(xs, ys)` holds when `ys` is no longer than
`xs` and every target entry satisfies this table at the same offset.
It must work for **every** realization of the source, including different
padding contents. A shorter target describes just the leading bytes.

| Target | Required source |
|---|---|
| `Data(b)` | `Data(b)` |
| `Pad` | any entry, subject to the separate access and protection rules |
| `Ptr(l, i)` | `Ptr(l, i)`, including origin and logical identity |
| `Ref` | same loan and fragment, with the shared projection below |
| `Cell` | same id and fragment, with the two directions below |

A reference fragment stands for a fragment of **whatever** location
realizes that loan. All its fragments agree. For each such location,
project the pointee there, with its provenance, scope, valid access and
alignment. An embedded reference needs this for every possible placement,
for example by divisibility of the type alignments. No snapshot operation
reveals the location. Two equal pointee snapshots cannot identify loans.
A raw pointer conveys no right to follow it. A pointer, a loan and a
number are distinct cases even at the same machine address.

r[recast.lends]
`lends(x,y)` requires the protected occurrences of `y` to form an ordered
subsequence of those of `x`. Match each at most once, with its complete
identity, value, type, scope and mode under `reprchange.parts`. Include
zero-width occurrences, nominal destruction and linear duties, thread
markers, permissions and borrows. Retain a projected loan's original
identity and record its projection separately. A cell occurrence retains
its id and access protocol. Only a separately justified access translation
may change what a loan or cell presents. The lender retains the entire
sequence. Neither a snapshot nor this fact transfers any of its rights.

r[recast.cell]
A cell description identifies a single cell and fragment and constrains
the **whole** contents. It exposes no current value. A change of view
requires `two_way(c, back)`, meaning that each map applies to every
well-formed content of its input type and is exact there. Require this
even for shared access. In addition, retain the access discipline of
chapter 217, including the actual right, identity, alignment, permitted
operations, deposits and ordering. A bare cell's right changes only in a
joint operation consuming that right and accounting for its mapped value.
A layout proof alone never changes a protocol or permits a plain access
to an atomic. Refuse issuance without a translation for every permitted
operation, including interference through the original view. Treat a cell
of width zero by its protected occurrence even though it has no fragments.

Here `Cell` in the table is a logical description. It grants none of
the byte classes prohibited by `cell.bytes`. In particular, a successful
test of one load cannot restrict what another writer may store.

## Conversion evidence

r[recast.compose]
A logical `Recast<A,B>` supplies a domain `when(x)`, a well-typed
`map(x,h)` for each proof `h` of the domain, and evidence `same` of
coverage and `lent` of lending to that result for every such input.
`then(c,d)` requires both domains in sequence and maps through their
common intermediate snapshot. It composes both proofs. `same<T>()`
is total identity. There may be multiple conversions for a pair.
`Transmute<B>::recast` selects a default. Omitting an explicit map
changes none of the obligations.

`prefix<T,N,K>` needs `K ≤ N`. `flatten<T,M,N,K>` and its reverse
need `K = M * N`. Each preserves the selected elements in order.
`each` and `each_slice` require equal strides and the domain at every
index. Coverage of a short first element alone cannot justify appending
a second at a shifted offset. `whole` needs the actual array count.
For positive chunk width, `chunks` needs an integral number of chunks.
Zero extent alone proves no count. All these are library constructions
with the same proof obligations as a user-written conversion.

r[recast.exact]
`keeps(x,y)` requires equality of the complete ordered protected sequences.
Their contributions must account for all holdings exactly once.
`exact(c,x)`, used with evidence that `c` applies, requires equal live
extents and `keeps` for the mapped result. Equality of byte lengths or
aggregate stakes alone does not establish this condition.

r[recast.value]
`transmute_by(a,c)` consumes a sized value once. Require the domain
at the input snapshot and exactness. The result has the mapped snapshot
and uses the input image. An ordinary move may use differently aligned
destination storage. This operation runs no check, destructor or map.

r[recast.check]
`Check<B>::check(&a)` returns a boolean equivalent to the domain of
the default conversion at the checked snapshot. Only a proof at the
snapshot being converted discharges the domain. A check borrows its
input and gives no alignment or ownership fact. An ordinary branch
proof works equally well. No decision procedure follows from a map.

## Borrowing the same place

r[recast.aligned]
`aligned(a,n)` is evidence about this live place for a positive
alignment. In the block model require `n` to divide the block alignment
and the offset. An established alignment implies each positive divisor.
`is_aligned_to<B,_>(a)` on success supplies the target alignment for this
place. A target implementation must justify its alignment judgment from
the actual address model. An equality between value snapshots cannot
transport it.

r[recast.shared]
`transmute_ref_by(a,c)` requires the domain, target alignment and a
shared loan permitting the mapped reads. It presents the mapped snapshot
at the same start for at most the source loan. It may omit a suffix.
Preserve the source record, the complete parent loan and its provenance.
Apply `reprchange.shared` to reborrows, projections, agreement and raw
access. In particular no typed authority issues from a view. Require
stability under all allowed changes. A byte that can change behind a
shared loan cannot thereby become an ordinary stable byte.

r[recast.slice]
`transmute_slice_by(a,n,c)` has the shared obligations with the element
alignment and also requires the runtime `usize` argument `n` to equal
the mapped count. The result pairs the original address with that count.
The mutable slice form uses the same rule for its entry metadata.
For a sized target no count is passed. A logical map cannot compute
runtime metadata.

r[recast.mutable]
`transmute_mut_by(a,c,back)` requires exclusive access, the forward
domain and exactness, and alignment for the target. Fix the place and
target metadata on entry. Require `returns(back,z,x)` for **every**
well-formed whole replacement `z` at that metadata, where `x` is the
entry source snapshot. Entry yields `c.map(x,ok)`. At close the source
has the snapshot given by `back` on the final target. Nested returns
compose in reverse order. Preserve the field, open-state, disjointness
and restoration requirements of `reprchange.write`.

r[recast.restore]
`returns(back,z,x)` requires the reverse domain at `z`, reverse exactness
and restoration of the source metadata, including the count of a slice
even at zero stride. `transmute_slice_mut_by(a,n,c,back)` fixes the
target count at `n` and requires this return proof for all replacements
of that count. No loan may close with missing fields or outstanding
child loans.

**Pending choice for both mutable forms.** These are the byte and
resource obligations. They do not imply the lens equations of
`reprchange.write`. Under that rule one must additionally prove that
writing back the initial view restores `x`, reading a write returns
the written value and the last write wins, on the reachable domain.
Whether instead to permit a change of pure history at close is open.
No example depends on relaxing these equations.

## Stored runs

r[recast.slots]
`transmute_slots_by(h,at,n,m,full,c)` consumes the exclusive holding
for a contiguous run of `n` source elements and returns the holding
for `m` target elements at the same location. Require positive strides,
equal element alignments, equal total byte extents, fitting bounds and
a legal transition of the Corp's books. `None` means vacant on both
sides and requires no value proof. For `Some(xs)` require exactly `n`
values, the domain and exactness on that slice, and exactly `m` values
in the mapped slice. Replace just those typed records and holdings.
No memory byte changes. Never read vacant storage as initialized.

In the examples `run_change<K,A,B>(x,y,at,n,m,before,after)` names
the separate Corp obligation. For every admissible memory and frame,
the input stake must authorize exactly this exclusive change. The new
record keys must be distinct from each other and the frame. The updated
view and stake must satisfy the books with the same frame, keeping every
other record, backing block and allocation obligation. Check this for
the actual source and target states. This predicate supplies neither
the layout arithmetic nor the conversion proof. The holding types use
the ordinary stake parameter `Holding<S,K,x>`.

A container must cover both initialized and spare runs, restore its
invariant and meet `reprchange.owner`'s capacity and deallocation
conditions. A proof about the live prefix alone cannot change a
capacity. No particular allocator or container is known to this rule.

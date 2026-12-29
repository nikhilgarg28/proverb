# Which logical operations should a captured slice expose?

- **Kind:** decision
- **Status:** open
- **Blocks:** common range proofs and snapshot receiver notation
- **Rules:** `logic.snapshot.sequence`, `std.logical.ranges`, `types.logical.snapshot.closed`, `logic.index.list`, `fn.method`, `mod.impl.package`, `mod.method.own`, `mod.method.clash`

## Question

[RFC 0181](../design/rfcs/0181-slice-proofs.md) proposes two
independent changes. Should std expose the checked range lemmas? Should
a captured slice support the element list's logical operations directly?

I recommend both. The lemmas alone keep explicit `snapshots(snap!(s))`.
Receiver syntax alone leaves every copying loop to rebuild its range proof.
Returning models on snapshot indexing would lose information required by
exact storage contracts. Keep `snap!(s)[i]` exact and `s[i]` in a
proposition modeled. Use the one-step view of proposed RFC 0186. Keep the list
operations on `List` and the closed snapshot projection in the compiler.

Should these operations be methods? I recommend starting with
`range_eq::{compose, join, at}` on proofs of `RangeEq`. A plain range
only names one span. If proof receivers are added later, the same
operations can read `ab.compose(bc)` and `ab.at(inside)`. Keep logical
indexing for data. Reusing runtime `Index` would bring in loans and
permissions. Defer a general logical indexing trait until another
collection needs the same dispatch. This leaves closed snapshots and
the existing list and runtime indexing decisions intact.

If we pursue proof receivers, should we start with inherent methods on
proofs of named propositions? I recommend the [explicit proof impl
sketch](../design/rfcs/0181-slice-proofs.md#possible-follow-up-methods-on-evidence).
It would extend the set of allowed impl targets while keeping the
defining-crate, visibility and duplicate-name rules from RFCs 0006 and
0073. Treating all imported lemmas as methods would need new lookup and
collision rules. Deferring proof methods keeps the library usable with
ordinary calls. This decision is independent of accepting the slice API.

Should `sublist(lo, hi)` produce another `List`? I recommend that it
should. It is total like its constituent operations. A caller wanting
to recover the original positions and ensure that neither interval
was clipped can use `RangeEq` and the two conversions. A separate
type with endpoints would need its own indexing rules and an equality
distinct from structural equality of the list contents.

## Log

### 2026-12-28, review of PR #952

The page, decoder and allocator examples exposed the same preservation
steps. The current compiler rejects `snap!(s).len()` with P0203.

### 2026-12-28, logical generics

Replaced the separate copy, fill and frame helpers with a single bounded
range equality. All three lemmas take two proofs. A caller supplies no
list, offset, length or index twice. Adjacency and physical read bounds
remain explicit in the contracts.

### 2026-12-28, proof receiver experiment

A logical structure representing a single span can already have a
checked method. The explicit `impl<...> @(RangeEq(...))` form parses
but checking it stops at P0300. Wrapping evidence in a structure runs
into the compiler's current limitation on reading a proof field.


### 2026-12-29

Revised the proposal to use the standard list index bound across plain
lists and snapshots. Keep the size proof in the snapshot and reserve
`.get` for a possible optional read. The rule does not grant an
implementation on a closed snapshot to user code.

### 2026-12-29, sublists

The draft build proves both conversions with the existing list laws.
A free function could not unfold a method outside its implementation
(P0250). The method `sublist_eq` now supplies the equation once. The
client uses congruence to take the same inner interval on both sides.

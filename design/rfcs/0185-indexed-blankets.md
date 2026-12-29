# RFC 0185: Blanket implementations with bounded lookup

- **Status:** draft
- **Issue:** issues/indexed-blankets.md
- **Supersedes:** none

## Summary

Let a trait's author give every suitable receiver a single implementation,
including the identity borrow. Permit further disjoint implementations
when the first type argument identifies them. A query checks at most two
additional heads regardless of the number of types, packages or formats.

This revises the legacy blanket ban and adds one case to the descent rule
in accepted RFC 0044. It retains the coherence and contract rules. It
requires no syntax change and depends on no Borrow, unsized-type or
conditional-method proposal. The examples are design fixtures. The
measurement below used the existing matcher, not an implementation of
this proposal.

## Motivation

A search accepting `K: Borrow<Q>` can compare an owned key to its
borrowed form. For an ordinary search at `Q = K` it needs `K: Borrow<K>`.
A `K: Model` bound alone cannot supply that evidence today. Generating
more implementations for known library types still misses a generic
client's private key.

```proverb
trait View<Q> {
    fn view(&self) -> &Q;
}

impl<T> View<T> for T {
    fn view(&self) -> &T {
        self
    }
}

struct Wrap<T> {
    item: T,
}

impl<T> View<T> for Wrap<T> {
    fn view(&self) -> &T {
        self.item
    }
}
```

Both `Wrap<u8>: View<Wrap<u8>>` and `Wrap<u8>: View<u8>` hold. The
caller must still determine which view it wants. No default chooses
between them. A real borrow implementation must also supply its view
on models and prove every required law. Neither identity of models
nor preservation of hash events follows from head selection alone.

## Design

The [proposed rules](../../spec/185-proposed-indexed-blankets.md) are
the normative patch. There are two independent checks.

### Where to look

Keep the existing index for ordinary receivers. In the trait's record
add an optional unkeyed implementation and a table from the first
ordinary argument's outer constructor to one blanket. A known goal probes
those two locations. This allows the following uses, subject to the
ordinary type and law checks.

| Use | Result | Reason |
|---|---|---|
| `impl<T: Model> Borrow<T> for T` | Yes | One unkeyed head. Proving `Model` drops one occurrence of `T`. |
| `impl<T> From<T> for T` beside `From<T> for Box<T>` | Yes | No finite `T` equals `Box<T>`. |
| `impl<T> Encode<Json> for T` and `Encode<Cbor> for T` | Yes | Different fixed argument keys. Additional formats cost one record each. |
| `impl<T> View<Tag<T>> for T` and `View<T> for T` | Yes | A key plus a disjoint identity. Both can be candidates for the same query. |
| `impl<T: Display> ToString for T` | Yes | One equal-size adapter step, subject to the edge check. |
| `impl<T: Clone> ToOwned for T` | Head allowed | Any concrete head in the same domain overlaps even if it lacks Clone today. Associated types, supertraits and their proofs still need separate checking. |
| `impl<T, U: From<T>> Into<U> for T` | No | Moves the receiver to a different position without descent. |
| `Encode<Format<u8>>` and `Encode<Format<u16>>` for all `T` | No | Same outer constructor. Distinct marker types work. |
| `impl<T: A> P for T` beside `impl<T: B> P for T` | No | Bounds never partition the candidate set. |

Ordinary heads with a variable in the first argument remain useful for
borrowing components. Allow them alongside the unkeyed identity. If a
trait also has a *keyed blanket*, require all its ordinary heads to have
fixed keys. Otherwise `N` such ordinary heads can force comparisons with
all `B` keyed blankets. This deliberately rejects a disjoint set in
`unindexed.reject.prvb`. Selecting a deeper key or the best column per
build graph complicates interfaces and invalidation. The first argument
is predictable even when implementations live in other packages.

### What the chosen head may require

Check decreasing goals as before. Allow a single plain same-receiver
step with identical ordinary arguments between two different traits.
Forbid composing such steps without descent by checking the source and
target sets are disjoint. For a fixed goal size the new step changes
a final rank from one to zero. Every other plain prerequisite decreases
the existing lexicographic measure (receiver size, whole goal size).
This extends its well-founded order. The rule on associated definitions
does not change. If projected bounds are enabled separately, keep their
own accounting and count blanket steps in any already counted subtree.

Swapping receiver and argument would break that reasoning. Suppose
`A(X,Y)` forwards to `B(Y,X)`, writing the receiver first. Allow also
`B(W<T>,U) -> A(T,W<T>)`. Its receiver decreases from `W<T>` to `T`,
and the larger argument is unrestricted. Starting at `A(T,W<T>)`
returns immediately to the same goal. Checking only for cycles among
forwarding declarations would miss this case.

### Cost and how to test it

With `N` ordinary heads and `B` blankets for one trait, build two
indexes and check the one unkeyed blanket against each other head once.
Compare each ordinary head to at most its one keyed blanket. Different
keys cannot overlap. This adds `O(N + B)` candidate pairs, plus ordinary
coherence work and the cost of unifying each actual pair. Maintain two
trait sets for the same-size prerequisite check. No graph traversal is
needed per call. The bounds concern candidate counts. Structural matching,
normalization, prerequisites and evidence construction still have costs.
Use interned types, memoized goal results in the current environment and a
cycle check. Do not enumerate all receiver types to expand a blanket.

A [matcher experiment at b74de4f44](https://github.com/nikhilgarg28/proverb/tree/b74de4f44/spikes/blanket-cost)
built synthetic declarations and exercised the production matcher and
coherence checker, bypassing declaration rejection. Run
`python3 spikes/blanket-cost/run.py` at that revision. Median selection
time in ns and complete coherence time in microseconds on one x86-64 CPU:

| Matcher input | 64 receivers | 1,024 receivers | Coherence at 1,024 |
|---|---:|---:|---:|
| Explicit identities | 256 | 287 | 2,412 |
| One blanket | 321 | 339 | 1,700 |
| One with identity prefilter | 250 | 280 | 1,700 |
| Eight scanned | 815 | 906 | 3,087 |
| 32 scanned | 2,445 | 2,572 | 9,634 |

The prefilter and explicit ranges overlap. A single head is plausible,
and the scan scales poorly. This experiment did not measure the proposed
keyed index or total compile time. Never discard the ordinary bucket
merely because two input types happen to be equal unless the full selected
blanket is known to match and coherence has succeeded.

## Rules

| Rule | Examples |
|---|---|
| `gen.impl.no-blanket` | `litmus/indexed-blankets/identity.accept.prvb`, `litmus/indexed-blankets/overlap.reject.prvb`, `litmus/indexed-blankets/formats.accept.prvb`, `litmus/indexed-blankets/same-key.reject.prvb`, `litmus/indexed-blankets/unindexed.reject.prvb` |
| `gen.impl.indexed` | `litmus/indexed-blankets/identity.accept.prvb`, `litmus/indexed-blankets/overlap.reject.prvb`, `litmus/indexed-blankets/formats.accept.prvb`, `litmus/indexed-blankets/same-key.reject.prvb`, `litmus/indexed-blankets/unindexed.reject.prvb` |
| `core.check.impl.indexed` | `litmus/indexed-blankets/identity.accept.prvb`, `litmus/indexed-blankets/overlap.reject.prvb`, `litmus/indexed-blankets/formats.accept.prvb`, `litmus/indexed-blankets/same-key.reject.prvb`, `litmus/indexed-blankets/prerequisite.accept.prvb`, `litmus/indexed-blankets/chain.reject.prvb`, `litmus/indexed-blankets/missing.reject.prvb`, `litmus/indexed-blankets/unindexed.reject.prvb`, `litmus/indexed-blankets/permutation.reject.prvb` |
| `core.check.impl.founded` | `litmus/indexed-blankets/prerequisite.accept.prvb`, `litmus/indexed-blankets/chain.reject.prvb`, `litmus/indexed-blankets/missing.reject.prvb`, `litmus/indexed-blankets/permutation.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Export head, key and prerequisite edge. Check aliases after expansion. Preserve structural model identities per RFC 0072. |
| Contracts, logic and proofs | Same full signatures and logical witnesses. A failed bound cannot redirect selection. No implicit law or converse. |
| Ownership and permissions | Only the trait package writes a blanket. Ordinary orphan checks, place borrows, size defaults and compiler-only class implementations stay in force. |
| Erasure and runtime behavior | Use the existing generic calling convention and erasure. No runtime type table. |
| Modules, compilation and caching | Check the selected graph before bodies. A new blanket can break downstream coherence or introduce method ambiguity. Treat it as a potentially breaking public change. |
| C interoperability | Only the existing concrete ABI is exported. |
| Diagnostics | Point at both heads with a common instance, or at the conflicting key, unindexed argument or pair of forwarding edges. Show a missing prerequisite at the call. |
| Trust model and Lean model | Model head matching, coherence, evidence substitution and descent in Lean. Core reconstructs keys and checks all rules, even for unused declarations. No trusted shortcut. |

Cache positive and negative queries against the receiver bucket, the
unkeyed slot, the selected argument bucket (including absence), current
bounds and the selected evidence's dependencies. Retain per-trait facts
about unkeyed ordinary heads and keyed blankets and the incoming and
outgoing forwarding edges. Recheck affected coherence pairs on edits.
A method-name query must also depend on the visible trait names and the
applicable blanket entries for that name. An unrelated name cannot force
a scan of the blanket catalog. Recheck inference and ambiguous method
calls after any relevant change.

## Alternatives

* Retain the ban and enumerate identities. This repeats laws and cannot
  discharge a bound for an unknown generic key.
* Permit only `Trait<T> for T`. This is a good smaller fallback if the
  keyed index costs too much. It excludes formats and adapters.
* Permit one arbitrary head per trait. This gives the same useful
  baseline and saves a probe, at the cost of independent formats.
* Allow every non-overlapping head. This needs a richer index and a
  bound on coherence work. A receiver-only scan fails the scaling test.
* Allow longer same-size paths by topologically sorting traits. This
  increases worst-case prerequisite depth and invalidation for a use
  case that needs only one step. Never use a depth cutoff as evidence.

## Prior art

Rust's [Borrow and BorrowMut](https://doc.rust-lang.org/src/core/borrow.rs.html)
use reflexive blankets even for unsized types.
[Conversions](https://doc.rust-lang.org/src/core/convert/mod.rs.html)
include reflexive From and the reversed Into adapter. AsRef forwards
through references and lacks a general reflexive implementation.
[ToOwned](https://doc.rust-lang.org/src/alloc/borrow.rs.html) and
[ToString](https://doc.rust-lang.org/src/alloc/string.rs.html) illustrate
same-receiver adapters. These are motivating shapes. Proverb treats
borrows as places and does not acquire Rust's unsized opt-out, overlap
reasoning or reference implementations here.

## Unresolved questions

The [owner decision](../../issues/indexed-blankets.md) covers the
exception, partition and single forwarding step together. Until then
the current blanket restriction is unchanged.

After acceptance, first extend the Lean relation and test arbitrary
substitution, occurs checks and the swapping counterexample. Then add
independent declaration checks in Core and the frontend, followed by
indexes, evidence and incremental invalidation. Exercise alias keys,
logical arguments, unused conflicts across packages, foreign blankets,
open generic calls, missing bounds, forged evidence and edits adding
and removing a conflicting declaration. The current rejection of a
local, unconditional
`impl<T> Marker for T` in `diagnostics/P0238.md` and
`compiler/crates/types/tests/ui/generic-methods/app/blanket.prvb`
would become an acceptance. Obtain explicit approval to migrate those
expectations in the implementation PR, retain rejection coverage for
a conflicting key and preserve the other diagnostics. This draft
changes neither test.

Measure clean, warm and single-edit builds on the same machine using
`cargo xtask bench --record` before and after and the repository's 5%
instruction gate. Separately compare declaration, lookup, Core and
invalidation counters for 0, 1, 8, 32 and 1,024 formats, and 64 and
1,024 receivers. Include misses, nested types, generic callers and
coherence failures. Require at most two extra candidate visits per
determined query and linear added coherence pairs. If the performance
gate fails, bring back the measured smaller alternative for a decision
before shipping. Finally migrate identity implementations and test both
ordinary and heterogeneous lookups in client packages.

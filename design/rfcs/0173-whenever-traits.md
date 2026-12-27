# RFC 0173: Traits required whenever a condition holds

- **Status:** draft
- **Issue:** issues/whenever-traits.md
- **Supersedes:** none

## Summary

A library can require a second trait exactly when a particular combination
of traits exists. For example, every implementation of `Borrow<Q>` must
prove that borrowing preserves and reflects equality whenever the key and
the query both implement `Eq`. A generic lookup function can use that law
from those three bounds alone. A type with no equality can still borrow.

The new trait has a name, one direct supertrait (its *anchor*) and a
`whenever` clause (its *guard*). The crate implementing the anchor owes
the implementation, including all required methods and proofs. Generic
implementations write their bounds explicitly.

Acceptance would add the [proposed rules](../../spec/173-proposed-whenever-traits.md).
It would leave existing declarations unchanged. Converting any library
trait would be a separate compatibility decision. This draft implements
no syntax and changes no trusted rule. Its package cases are paper
examples awaiting parser support and semantic tests.

## Motivation

### Borrowing a key for lookup

A map stores a key of type `K` but accepts a query of type `Q`. Its insertion
path hashes the key. Its lookup path hashes the query and compares it with
the borrowed view of a stored key. A reference with the right type and
lifetime alone gives the map too little information.

| Operation | What the map needs for all key models `a` and `b` |
|---|---|
| Equality lookup | `a == b` if and only if `view(a) == view(b)`. Otherwise one key can split into two or two keys can collapse into one. |
| Hash lookup | `K::trace(a) === Q::trace(view(a))`. Insertion and lookup must feed the same events to the same hasher. |
| Ordered lookup | `a <= b` if and only if `view(a) <= view(b)`. Both traversals must choose the same branch. |

Each type's own laws fall short. Both types could hash equal values
consistently while the key writes a tag before the payload and the query
writes only the payload. Two lawful total orders can run in opposite
directions. And a borrowed view can be useful even when neither type
has equality.

The [borrow proposal](https://github.com/nikhilgarg28/proverb/pull/913)
expresses these relations with ordinary `BorrowEq`, `BorrowHash` and
`BorrowOrd` traits. Its one-tuple can implement `Borrow<T>` and
`BorrowEq<T>` and have both hashing and ordering for suitable `T`, yet omit
the latter two compatibility proofs. Today a map can protect itself by
explicitly asking for the extra trait. The omission only surfaces at a use
that asks. With `whenever`, the author of the borrow must address it even
if nobody builds a map. Where preserving identity is inappropriate, a
weaker conversion such as `AsRef` remains useful.

### A required runtime operation

A collection interface might deliberately hide its storage and offer no
iterator. When elements support equality, every implementation must
provide a membership test. The interface cannot supply a general body.

```proverb
trait Collection<T> {}

trait Search<T>: Collection<T> whenever T: Eq {
    fn contains(&self, needle: &T) -> bool;
}

fn has<T: Eq, C: Collection<T>>(c: &C, needle: &T) -> bool {
    c.contains(&needle)
}
```

A tree and a packed array may implement the operation differently. Take
away `T: Eq` from `has` and the call is a type error. There is no value to
return in that case. The method is unavailable. An ordinary `where` bound
can restrict a call, and a default can supply a body. Neither requires
every collection author to supply a separate implementation precisely
where equality exists.

## Design

### Declaration and use

Here is how the borrowing laws could be grouped. These sketches use
the [hash proposal](https://github.com/nikhilgarg28/proverb/pull/902)
and omit imports and the body of the existing `Borrow` trait.

```proverb
pub trait BorrowEq<Q: ?Discard + Model>: Borrow<Q>
whenever Self: Eq, Q: Eq
{
    logic fn preserves(a: ModelOf<Self>, b: ModelOf<Self>, h: @(a == b))
        -> @(Self::view(a) == Self::view(b));

    logic fn reflects(a: ModelOf<Self>, b: ModelOf<Self>, h: @(Self::view(a) == Self::view(b)))
        -> @(a == b);
}

pub trait BorrowHash<Q: ?Discard + Model>: BorrowEq<Q>
whenever Self: Hash, Q: Hash
{
    logic fn preserves_trace(a: ModelOf<Self>)
        -> @(Self::trace(a) === Q::trace(Self::view(a)));
}
```

`BorrowOrd<Q>` could likewise anchor on `BorrowEq<Q>` and require both
orders. In Proverb, `Hash` in the proposal and `Ord` each require `Eq`.
Neither follows from `Eq`. For a caller with `K: Borrow<Q> + Hash` and
`Q: Hash`, the two equality bounds enable `BorrowEq<Q>`, then the two
hash bounds enable `BorrowHash<Q>`. The caller may invoke
`<K as BorrowHash<Q>>::preserves_trace(a)`. The proof is the one the
implementer wrote. The compiler never infers the equation from `Eq`.

A caller may instead write `K: BorrowHash<Q>` and recover the anchor
and guards, including bounds on `Q`. All ordinary parameter requirements
still apply. A generic body is checked once. A later concrete use cannot
supply a missing bound to that body.

The proposed spelling is `trait C<Q>: A<Q> whenever Self: P + R, Q: S`.
The comma and `+` both mean conjunction. Use an ordinary `impl C<...> for ...`
to provide the members. The implementation does not repeat `whenever`.

- Only a conditional declaration needs exactly one direct supertrait.
  Ordinary traits keep multiple supertraits. The anchor must carry every
  parameter unchanged and in order. For example, `C<Q>: A` leaves the
  implementation of `A` responsible for an unrelated choice of `Q`.
- In the first version guards test ordinary, receiver-only traits on
  `Self` or a parameter. There are no fresh variables, negative tests,
  disjunctions, projections or value-dependent tests. A guard trait may
  have its own associated types or supertraits. The conditional trait
  itself may declare required and default functions and laws.
- Conditional traits may anchor other conditional traits. Draw edges
  from a declaration to what it requires, including each guard. Reject a
  cycle. Follow implications at use sites from known evidence, recording
  each reached application once. An implication cannot justify its own
  premise or prove its own law.
- Two traits with the same anchor and guard are two independent promises.
  Both must be implemented. Ordinary visibility and lookup still apply.
  If both define `code`, write `<K as First<Q>>::code(&key)` or qualify
  it with `Second`. Activation imports no names and assigns no priority.

### Who owes the implementation?

The crate declaring the anchor trait controls which obligations attach
to it. The crate defining a particular anchor **implementation** supplies
the corresponding conditional implementations. These two crates may
differ. A provider must also pass the usual ordered local-type test.
Reexports, crate build order and the order of declarations change neither
owner. A chain keeps the same implementation owner at every step.

Why avoid a rule that the last implementer pays? Suppose `wire` declares
`Source` and `Sink`. One crate implements `Source` for its `Reader`.
An independent crate implements `Sink` for its `Writer`. Only an
application sees both types. Neither dependency can name the other type,
and the application owns neither type nor the proposed `Transfer` trait.
A requirement for every such pair has no legal supplier. Instead require
an explicit relation such as `Route<Writer> for Reader` as the anchor.
The obligation begins only where someone can legally implement that
relation. An application may need a local wrapper to do so.

Two ways a guard can become true later have different consequences.

1. Crate A defines `UserId`. Crate B defines `User`, implements
   `Borrow<UserId> for User` and hashes `User`. Suppose equality and
   its compatibility law are already present. While `UserId` has no hash,
   B owes no trace proof. If A adds `Hash for UserId`, rebuilding B now
   requires B's proof. The diagnostic points to B's borrow and names the
   new guard implementation in A. A dependency upgrade can break B.
2. A library implements `Base<Q> for Key<Q>` for every `Q`. Its conditional
   trait requires `Q: Mark`. A client can add `Mark for Local` and use the
   library's `impl<Q: Mark> Extra<Q> for Key<Q>` immediately. The client
   owns `Local` and might otherwise pass the orphan test for
   `Extra<Local> for Key<Local>`. It cannot take over the library's obligation.

### Generic coverage

For **every substitution** satisfying the anchor implementation and
the guard, there must be **exactly one** valid conditional implementation.
There are two independent checks.

1. **Is the implementation valid everywhere it claims?** Its written
   bounds must establish the anchor and every guard. Check the member
   bodies under those bounds. Do this even for an unused implementation.
2. **Does it cover everywhere it is required?** For each possible case
   of the anchor and guard, the case must imply the provider's bounds.
   Reject a stricter provider even if every known client meets them.

For example, assume three independent marker traits `Input`, `Stored` and
`Mark`, a type `Wrap<T>`, and a trait `Base<Q>`.

```proverb
trait Extra<Q>: Base<Q> whenever Self: Mark, Q: Mark {}

impl<T: Input> Base<T> for Wrap<T> {}
impl<T: Stored> Mark for Wrap<T> {}

impl<T: Input + Stored + Mark> Extra<T> for Wrap<T> {}
```

| Source | Requirement after matching |
|---|---|
| `Wrap<T>: Base<T>` | `T: Input` |
| `Wrap<T>: Mark` | `T: Stored` from that implementation |
| Query `T: Mark` | `T: Mark` for an arbitrary `T` |

Dropping `Stored` from the last line makes the implementation invalid.
Adding `Special` leaves a gap for any `T` without that guarantee. Listing
the one currently known qualifying type leaves the same gap. Explicit
bounds need only entail the requirements. For instance `Ord` already gives
`Eq`. The compiler neither copies absent bounds onto an implementation
nor exposes the premises of a selected implementation to generic callers.

### When the required bounds cannot be written

Change `Key<Q>` in the client example to a fixed type `Key`.

```proverb
trait Extra<Q>: Base<Q> whenever Q: Mark {}
impl<Q> Base<Q> for Key {}
impl<Q: Mark> Extra<Q> for Key {}
```

The last line looks like exact coverage. It fails an independent check.
Under [RFC 0044](0044-impl-termination.md), the receiver of the required
bound, `Q`, must be smaller than or no larger than the implementation
receiver. It mentions `Q` once and `Key` mentions it zero times. Even
though the trait argument fixes `Q`, the bound fails the occurrence
test. With `Key<Q>` the same bound is strictly smaller and is legal.

Omitting the last line leaves an uncovered case. Omitting `: Mark`
makes the provider unable to establish its guard. The draft therefore
rejects this combination of declarations. A diagnostic should explain
the termination restriction instead of suggesting an illegal provider.
This matters for a library considering a new obligation on an existing
anchor whose clients already implement it for arbitrary queries.

### Computing the cases

A *region* is a structural head together with assumptions on its free
parameters. Use the following conservative check.

1. Start with one anchor implementation at a time. Substitute its head
   into the guard. Include declared bounds and ordinary parameter
   requirements, including the usual `Discard` defaults and relaxations.
2. For a constructed subject like `Wrap<T>`, unify it with each matching
   guard implementation head. Rename parameters apart, reject cyclic
   substitutions and carry **one shared substitution** through all guards,
   the anchor and all accumulated bounds. Include the selected head's
   explicit prerequisites. A derive contributes the implementation it
   generates. Use ordinary structural coherence, including the identity
   of model heads as written.
3. Postpone a guard on an unconstrained variable. Revisit it if another
   match fixes its outer constructor. Otherwise keep it universally
   quantified with that bound. Discard structurally incompatible cases
   and definitively impossible ground requirements. A missing head on
   a fixed constructor counts only when the orphan rules exclude a new
   downstream provider. Keep unresolved symbolic conditions. Never
   interpret an unsupported check or exhausted search as impossibility.
4. In each remaining region, hold its parameters fixed and instantiate
   only the proposed provider. One provider must match the whole region
   and its bounds must follow by ordinary evidence. A provider can cover
   multiple regions. Overlap is still checked on heads alone, before
   considering bounds. No priority or specialization is introduced.

For example, replace the generic receiver guard implementation above
with `Mark for Wrap<u32>` and `Mark for Wrap<bool>`. With only the receiver
guard, two disjoint implementations suffice, one for each type that also
meets the anchor. With the query guard too, if only `bool` implements
`Mark` and both implement `Input`, only the boolean case remains. The
checker cannot combine `Wrap<u32>` with the query `bool` since both
positions share `T`.

This check can reject a program whose symbolic conditions are in fact
impossible. It avoids proving arbitrary negative facts or partitioning
an abstract type by all the implementations in today's graph. Index by
trait and outer constructor, prune incompatible heads early and share
identical remaining checks. The number of combinations can still grow
as a product of the matching heads of independent guards.

## Rules

All eight rules are proposed additions. Each fixture marks only the
sources that need the new grammar as pending.

| Rule | Examples |
|---|---|
| `gen.whenever.anchor` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/two-anchors.reject.json`, `litmus-packages/whenever/uncovered.reject.json` |
| `gen.whenever.guard` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/guard-argument.reject.json` |
| `gen.whenever.acyclic` | `litmus-packages/whenever/chain.accept.json`, `litmus-packages/whenever/cycle.reject.json` |
| `gen.whenever.owner` | `litmus-packages/whenever/foreign-declaration.reject.json`, `litmus-packages/whenever/future-type.accept.json`, `litmus-packages/whenever/repaired.accept.json` |
| `gen.whenever.requires` | `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/implement.accept.json`, `litmus-packages/whenever/too-weak.reject.json` |
| `gen.whenever.regions` | `litmus-packages/whenever/before.accept.json`, `litmus-packages/whenever/correlated.accept.json`, `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/missed-head.reject.json`, `litmus-packages/whenever/two-heads.accept.json` |
| `gen.whenever.coverage` | `litmus-packages/whenever/after.reject.json`, `litmus-packages/whenever/enumerated.reject.json`, `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/fixed-receiver.reject.json`, `litmus-packages/whenever/missed-head.reject.json`, `litmus-packages/whenever/repaired.accept.json`, `litmus-packages/whenever/too-strong.reject.json`, `litmus-packages/whenever/two-heads.accept.json` |
| `gen.whenever.use` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/chain.accept.json`, `litmus-packages/whenever/future-type.accept.json`, `litmus-packages/whenever/implement.accept.json`, `litmus-packages/whenever/missing-query.reject.json`, `litmus-packages/whenever/reverse.accept.json`, `litmus-packages/whenever/same-guards.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The declaration exports its anchor, guard and members. Ordinary `where`, multi-parent traits, explicit implementations, coherence and the ban on specialization keep their meaning. |
| Contracts, logic and proofs | Check the full signature and each required proof. Call a law explicitly. Preserve the ordinary rules for unfolding, proof termination and defaults. A failed law blocks the implementation. |
| Ownership and permissions | Each method keeps its declared receiver mode, `needs`, `gives` and lifetime rules. Meeting a guard creates no permission. |
| Erasure and runtime behavior | A call uses the selected ordinary trait member. A proof erases. There is no dynamic test for trait availability. Ordinary runtime method evidence may still have to be passed. |
| Modules, compilation and caching | Export the obligations with the anchor. Track affected anchor and guard heads, including empty lookups, derive output and transitive requirements. Recheck after additions and removals, even across crates. A private body edit that leaves a checked signature intact need not repeat structural coverage. |
| C interoperability | No new C surface or ABI. |
| Diagnostics | For a missing provider show the anchor, the guard implementations, the uncovered head and sufficient bounds. For an overconstrained provider underline the extra bound. For a failed call identify the missing premise. For wrong ownership identify the crate and matching anchor implementation. |
| Trust model and Lean model | No additional trusted function or law. Elaboration must supply evidence that Core can check independently, including in a generic body. A coverage result by itself proves no user proposition. |

### Consistency with existing decisions

The proposal adds a responsibility check to [RFC 0006](0006-code-organization.md)
and preserves the abstract checking of [RFC 0007](0007-generic-declarations.md).
It retains [full implementation contracts](../decisions/impls-restate-full-trait-signatures.md),
[structural model head identity](../decisions/equal-structural-models.md)
and [syntactic termination](../decisions/syntactic-impl-termination.md).
The guard is a declaration requirement like a supertrait. Treating it as
an inferred implementation bound could violate [RFC 0044](0044-impl-termination.md)
when the receiver has the same size as the head. This proposal keeps the
two checks separate. It does not depend on the proposed relaxation in
[RFC 0099](0099-projected-bounds.md).

[RFC 0089](0089-impl-evidence.md) assigns selection to elaboration and
checking to Core. Its evidence for a bound or a path through supertraits
alone cannot combine two independent abstract bounds. For example,
`K: Base<Q>` and `Q: Mark` may be supplied by unrelated parameters.
The elaborator must explain how a call to an `Extra<Q>` member obtains
its dictionary. It cannot project one unconditionally from `Base<Q>`,
recover hidden bounds by running an implementation backwards, or ask Core
to search. The representation is an open design question below.

## Alternatives

- **Keep ordinary compatibility traits.** This works today and allows a
  conventional opt-in relation. Every consumer must ask for it. An omitted
  proof remains invisible until a consumer does.
- **Put a bound on the method or supply a default.** This handles operations
  defined uniformly in terms of other members. It leaves no separate place
  to require a representation-specific proof on only part of an existing
  implementation's domain.
- **Nest the additional members in the anchor.** Ownership is clear, but
  one generic body may need several disjoint implementations and a client
  loses an ordinary trait name for the combined capability.
- **Allow several equal parents and charge the last implementer.** The
  independent `Reader` and `Writer` example has no such owner. Picking the
  first bound as a tie-breaker would make order determine responsibility.
- **Infer the missing implementation bounds.** Adding an implementation
  elsewhere could silently narrow an existing provider. Explicit bounds
  show precisely where its bodies must work. Diagnostics can suggest them.

## Prior art

[Rust's Borrow](https://doc.rust-lang.org/std/borrow/trait.Borrow.html)
documents the equality, order and hashing agreements needed for borrowed
lookup. Proverb can ask for actual proofs. [Rust's Iterator](https://doc.rust-lang.org/std/iter/trait.Iterator.html)
and [GHC's constrained class methods](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/constrained_class_methods.html)
illustrate bounds on individual operations. The extra step here is a
separately named implementation obligation with an owner and a coverage
check across generic implementations.

## Unresolved questions

The [decision issue](../../issues/whenever-traits.md) collects the choices.
The first four block implementation of the indicated part. The last
can be deferred by keeping the initial scope. The recommendations are
for review.

1. **How does evidence travel through generic calls?** This blocks the
   Core design. Prefer passing checked extra evidence at a signature
   boundary where the premises meet. Compare a checked function from
   guard evidence stored with the anchor. Require a Lean substitution
   argument, identical selection along different paths, no circular
   evidence and no global implementation search in Core.
2. **How conservative should symbolic coverage be?** This blocks finalizing
   the checker. Prefer the finite head intersections above. A residual
   bound such as `Pair<T>: P` can be impossible for every `T` yet still
   require coverage. Decide whether to expand prerequisites recursively.
   Require a termination argument and measurements on products of guards
   before adopting a more permissive check. For the [fixed receiver
   case](#when-the-required-bounds-cannot-be-written), prefer rejection
   unless a separate change to RFC 0044 can justify the bound.
3. **What changes are breaking for libraries?** This blocks publication
   and migration guidance. Prefer treating a new obligation or a newly
   activated concrete guard as potentially breaking. Require a clean and
   incremental rebuild to agree when a dependency adds or removes an
   implementation. Decide whether public anchors must also make their
   conditional traits and guards public so downstream owners can name them.
4. **How should the grammar preserve existing names?** This blocks parser
   and formatter work. Prefer a contextual `whenever` after the anchor.
   Test an existing identifier named `whenever`, multiline guards and
   ordinary multi-supertrait declarations.
5. **Which generalizations should follow?** The initial scope leaves
   parameterized guard traits, class guards, projections, indexed heads,
   conditional associated types, automatic derivation of providers and
   bounds on erased trait values for later decisions. Require a motivating
   program, unambiguous ownership and checked evidence for each extension.

### Implementation and verification after acceptance

First model the coverage and evidence rules in Lean. Check abstract
substitution and reject forged, missing, mismatched and circular evidence.
Then add parser, formatter and elaborator support in build PRs, with
diagnostics at the declaration even in the absence of a call. Replay the
package cases on both sides of each boundary. In particular, remove a
provider, strengthen it by one bound and add a downstream type after the
anchor crate is compiled. Compare fresh and incremental results across
dependency edits. Measure cold and warm checking with independent and
correlated guards. Check runtime dispatch and proof erasure separately.
Finally try the borrow laws on one-tuples and a deliberately incompatible
hash trace before proposing any standard library migration.

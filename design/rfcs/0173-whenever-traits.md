# RFC 0173: Traits required whenever a condition holds

- **Status:** proposed
- **Issue:** issues/whenever-traits.md
- **Supersedes:** none

## Summary

**The anchor owner must provide the implementation. Generic callers
must name the capability they use.** For example, the library can require
`BorrowHash<Q>` for every `Borrow<Q>` implementation whose key and query
both implement `Hash`. A lookup that uses the trace law writes
`K: BorrowHash<Q>` and `Q: Hash`. A borrow without hashing remains useful.

`whenever` adds a check at the declaration of an implementation. Separate
bounds on a generic caller never synthesize the combined trait. Calls
keep ordinary evidence and dispatch. The
[explicit-use decision](../decisions/explicit-whenever-use.md) applies
to this proposal. Acceptance would add [chapter 173](../../spec/173-proposed-whenever-traits.md)
and amend two grammar rules in [chapter 30](../../spec/30-proposed-surface-grammar.md).
Library migration and compiler changes are separate work.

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

A collection may hide its representation and expose no iterator. When
its elements support equality it must supply a membership test, even
though the interface has no way to write a general body.

```proverb
trait Collection<T> {}

trait Search<T>: Collection<T> whenever T: Eq {
    fn contains(&self, needle: &T) -> bool;
}

fn has<T: Eq, C: Search<T>>(c: &C, needle: &T) -> bool {
    c.contains(&needle)
}
```

Replacing `C: Search<T>` with `C: Collection<T>` loses the method, even
with `T: Eq`. There is no fallback value. A concrete call can resolve an
ordinary `Search` implementation without a written generic bound.

## Design

### Declaration and use

These sketches use the [hash proposal](https://github.com/nikhilgarg28/proverb/pull/902)
and omit imports and the existing `Borrow` declaration.

```proverb
pub trait BorrowEq<Q: ?Discard + Model>: Borrow<Q>
whenever Self: Eq, Q: Eq
where ModelOf<Self>: Equiv, ModelOf<Q>: Equiv
{
    logic fn preserves(a: ModelOf<Self>, b: ModelOf<Self>, h: @(a == b))
        -> @(Self::view(a) == Self::view(b));

    logic fn reflects(a: ModelOf<Self>, b: ModelOf<Self>, h: @(Self::view(a) == Self::view(b)))
        -> @(a == b);
}

pub trait BorrowHash<Q: ?Discard + Model>: BorrowEq<Q>
whenever Self: Hash, Q: Hash
where ModelOf<Self>: Equiv, ModelOf<Q>: Equiv
{
    logic fn preserves_trace(a: ModelOf<Self>)
        -> @(Self::trace(a) === Q::trace(Self::view(a)));
}
```

`Hash` in the proposal and `Ord` each require `Eq`. For a hashable key
and query the borrow owner therefore owes `BorrowEq<Q>` first, then
`BorrowHash<Q>`. `BorrowOrd<Q>` could similarly anchor on `BorrowEq<Q>`.
A missing link is an error at the implementation even if no one calls it.

| Generic signature fragment | Can call `<K as BorrowHash<Q>>::preserves_trace(a)`? |
|---|---|
| `Q: Hash, K: Borrow<Q> + Hash` | No. The compatibility proof is missing from the signature. |
| `Q: Hash, K: BorrowEq<Q> + Hash` | No. Equality agreement alone supplies no trace law. |
| `Q: Hash, K: BorrowHash<Q>` | Yes. The ordinary bound selects the proof, once generic law calls work through Core. |

The anchor and receiver guards act as ordinary supertraits at use sites.
Write required query bounds on the query parameter, as in `Q: Hash`.
For example, read `trait C<Q>: A<Q> whenever Self: P, Q: R` at a call
like `trait C<Q: R>: A<Q> + P`. Forwarding a call uses
`fn pass<Q: R, K: C<Q>>`. There is no new way to extract an independent
dictionary for `Q` from `K`. A stronger ordinary bound that includes C
works too. Qualification selects a name and cannot create evidence.

### Syntax and limits

- `whenever` is contextual after the supertrait list. A conditional
  declaration has one direct anchor carrying all type parameters in
  declaration order. Ordinary traits still allow several supertraits.
  Copy the anchor's type parameter declarations, including `?Discard`.
  A provider uses ordinary `impl` syntax with its own explicit bounds.
- Commas and `+` both mean conjunction. Guards test ordinary traits
  taking only a receiver, on `Self` or a type parameter. A trailing
  `where` may repeat consequences of those bounds and the anchor.
  In the sketch, `Eq` already requires the model's `Equiv`. An unrelated
  `where Self: Special` cannot quietly shrink the obligation.
- Reject cycles among declaration requirements, including guards.
  Two traits with identical requirements remain distinct. A caller with
  both bounds can disambiguate `code` with `<K as First<Q>>::code(&key)`.
  No name is imported implicitly.
- An index must not narrow a head in v1. A provider for `Two<a, a>` does
  not cover an anchor and guard for every `Two<a, b>`. Erasing indices
  suffices to detect overlap, but would miss the gap at `Two<0, 1>`. So
  every logical or constant argument in a header is a parameter of that
  implementation, written there once and mentioned in no bound. Such a
  header applies at every index in isolation. `gen.impl.const` already asks this of constants. This admits
  `impl<T, const N: usize> Borrow<[T]> for [T; N]` and heads over
  `Ref<k, T>`. The same holds for guard heads and for headers met when
  expanding prerequisites. It still refuses an implementation that must
  write one index twice, such as `Extra<Two<a, b>> for Wrap<Two<a, b>>`.
  A future extension would need to carry index equalities.

Keep indices distinct when unifying **ordinary type parameters** too.
An implementation for `Pair<T, T>` can serve `Pair<At<n>, At<n>>` at
every `n`. In a guard, matching that same head against an anchor for
`Pair<At<a>, At<b>>` would equate two independent indices. Reject
that intersection in v1. At the provider check, the same `T` cannot
cover a region with two independent type variables either. These checks
compare the whole type each time a variable recurs. The overlap check
continues to ignore indices.

### Who owes the implementation?

The crate declaring the anchor trait controls which obligations attach
to it. The crate defining a particular anchor **implementation** supplies
the corresponding conditional implementations. These two crates may
differ. A provider must also pass the usual ordered local-type test.
Reexports, crate build order and the order of declarations change neither
owner. A chain keeps the same implementation owner at every step.

A public anchor exposes an obligation downstream. Require a public path
to the conditional trait and each guard, including through re-exports.
A dependency upgrade that activates a new obligation is potentially
breaking. Release policy accounts for this risk. No language rule
compares the old and new versions.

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
   new guard implementation in A. This upgrade can break B. An
   application depending on both cannot supply the missing proof. It
   needs a repaired B or compatible dependency versions.
2. A library implements `Base<Q> for Key<Q>` for every `Q`. Its conditional
   trait requires `Q: Mark`. A client can add `Mark for Local` and use the
   library's `impl<Q: Mark> Extra<Q> for Key<Q>` immediately. The client
   owns `Local` and might otherwise pass the orphan test for
   `Extra<Local> for Key<Local>`. Its own provider would overlap the
   library's provider. Checking coverage locally and overlap globally
   already excludes it. No additional ownership test is needed.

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
`Eq`. The implementation keeps its written bounds. Generic callers have no
access to hidden prerequisites of a selected implementation.

### Checking generic coverage

Start with the anchor head and its declared conditions. Call a possible
head with the conditions on its remaining variables a *region*.

1. **Intersect the guard heads.** Freshen parameters and unify constructed
   subjects with matching implementation heads, including derives. Use
   one substitution across the whole region and reject infinite types.
   Revisit a guard if a later match fixes its outer constructor. A guard on
   a remaining free variable stays a requirement on every possible type,
   including future client types. A fixed constructor and a receiver-only
   guard leave no orphan opening downstream. An empty lookup there can
   exclude a case. Record that lookup for incremental checking.
   Include the anchor's and each selected implementation's class bounds.
   Reduce them again after substitution by the ordinary class rules.
   For example, take `impl<T> Mark for Cup<T>` and
   `impl<U: ?Discard> Base for Cup<Bag<U>>`. If `Bag<U>` holds just a
   `U`, the guard needs `Bag<U>: Discard`, hence `U: Discard`. A provider
   with that bound covers the region. A guard requiring `Copy` likewise
   needs the enclosing type to support copying and every copied field
   to be `Copy`. An impossible class requirement leaves an empty region.
2. **Resolve associated bindings.** Follow the rules built in
   [#484](https://github.com/nikhilgarg28/proverb/pull/484) for
   [RFC 0099](0099-projected-bounds.md). Its document still says
   `proposed`. The [decision](../decisions/projected-bounds-in-implementations.md)
   and compiler support projected bounds. For
   `impl<X: Show, I: Source<Item = X>> Mark for Wrap<I>`, the head fixes
   `I` and the binding fixes `X` as `I::Item`. Carry `I::Item: Show` into
   the region. Resolve bindings in rounds, for providers too. Preserve
   equality constraints and leave unresolved projections symbolic.
3. **Follow constructed prerequisites.** Suppose the anchor asks for
   `T: Show` and a guard fixes `T = Option<U>`. The only applicable head
   is `impl<U: Show> Show for Option<U>`. Include `U: Show` and accept
   the natural provider with that bound. Repeat for prerequisites that
   have a matching head for the whole subject without specializing
   remaining region variables. Drop impossible cases only where ordinary
   coherence and the orphan rules justify it. This is analysis of the
   selected declarations. A caller cannot infer `U: Show` by inverting
   an abstract dictionary.
4. **Check each provider against a whole region.** Keep the region's
   variables rigid. Instantiate the provider's parameters and check its
   prerequisites. Include the default `Discard` on every unmarked type
   parameter. Forgetting `?Discard` on the provider can exclude linear
   queries. Neither observed clients nor an exhaustive list of today's
   concrete witnesses covers a free variable.

For example, two guard heads `Mark for Wrap<u32>` and `Mark for Wrap<bool>`
can require two disjoint providers. If the guard also requires `T: Mark`
and only `bool` of those types qualifies, only the second remains.
The receiver and query share `T`. A match on one side fixes the other.

Each initial guard is processed at most once per branch. Plain recursive
requirements decrease by [RFC 0044](0044-impl-termination.md). For
projected search apply chapter 99's work, depth and size limits, including
to the requirements below a projection. Exhaustion, ambiguity or
unsupported reasoning cannot discharge coverage. Avoid blindly splitting
nested symbolic requirements. A decreasing head for each concrete input
alone does not bound the number of symbolic specializations. Independent
guard heads can still multiply the number of regions.

### When the required bounds cannot be written

```proverb
trait Extra<Q>: Base<Q> whenever Q: Mark {}
impl<Q> Base<Q> for Key {}
impl<Q: Mark> Extra<Q> for Key {}
```

The provider fails RFC 0044's occurrence test. `Q` occurs in the bound's
receiver but never in `Key`. The same happens with a generic receiver
`Wrap<T>` unrelated to `Q`. With `Key<Q>` the bound is strictly smaller
and legal. The existing counted search in RFC 0099 applies to projections.
This plain bound does not qualify. The proposal rejects an uncovered anchor
even in this case. Diagnostics should explain the restriction instead of
suggesting an illegal provider. Extending counted search to these bounds
would be a separate change.

A projected argument can have the same limitation even when the receiver
determines it completely.

```proverb
trait Src { type Item; }
trait Base<Q> {}
trait Mark {}
trait Extra<Q>: Base<Q> whenever Q: Mark {}
struct W<T> { x: T }
impl<U, T: Src<Item = U>> Base<U> for W<T> {}
```

The guard asks for `U: Mark`. Adding that bound to the corresponding
`Extra<U>` implementation fails the occurrence test (P0236). Only `T`
occurs in `W<T>`. Writing `where T::Item: Mark` instead passes counted
search, but ordinary evidence does not transfer that bound to `U` through
`Item = U` (P0225). Neither spelling supplies a provider in v1, so this
anchor is rejected. Using binding equalities to transfer evidence would
be a separate change.

## Rules

Ten proposed rules and two proposed grammar amendments.

| Rule | Examples |
|---|---|
| `syntax.lex.contextual` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/identifier.accept.json`, `litmus-packages/whenever/impl-clause.reject.json` |
| `syntax.trait-impl` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/impl-clause.reject.json` |
| `gen.whenever.anchor` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/narrowed.reject.json`, `litmus-packages/whenever/restated.accept.json`, `litmus-packages/whenever/two-anchors.reject.json`, `litmus-packages/whenever/uncovered.reject.json` |
| `gen.whenever.guard` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/guard-argument.reject.json` |
| `gen.whenever.acyclic` | `litmus-packages/whenever/chain.accept.json`, `litmus-packages/whenever/cycle.reject.json` |
| `gen.whenever.owner` | `litmus-packages/whenever/foreign-declaration.reject.json`, `litmus-packages/whenever/future-type.accept.json`, `litmus-packages/whenever/repaired.accept.json` |
| `gen.whenever.visibility` | `litmus-packages/whenever/private-extra.reject.json`, `litmus-packages/whenever/private-guard.reject.json`, `litmus-packages/whenever/public.accept.json` |
| `gen.whenever.requires` | `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/helper-cycle.reject.json`, `litmus-packages/whenever/implement.accept.json`, `litmus-packages/whenever/missing-query.reject.json`, `litmus-packages/whenever/too-weak.reject.json` |
| `gen.whenever.domain` | `litmus-packages/whenever/array-length.accept.json`, `litmus-packages/whenever/distinct-indices.accept.json`, `litmus-packages/whenever/fixed-index.reject.json`, `litmus-packages/whenever/head-parameters.accept.json`, `litmus-packages/whenever/indexed-guard.reject.json`, `litmus-packages/whenever/indirect-index.reject.json`, `litmus-packages/whenever/reference.accept.json`, `litmus-packages/whenever/same-type.accept.json`, `litmus-packages/whenever/two-indices.reject.json` |
| `gen.whenever.regions` | `litmus-packages/whenever/model-gap.reject.json`, `litmus-packages/whenever/model-disjoint.accept.json`, `litmus-packages/whenever/binding-conflict.accept.json`, `litmus-packages/whenever/class-impossible.accept.json`, `litmus-packages/whenever/class-bag-gap.reject.json`, `litmus-packages/whenever/class-bag.accept.json`, `litmus-packages/whenever/before.accept.json`, `litmus-packages/whenever/constructed-gap.reject.json`, `litmus-packages/whenever/constructed.accept.json`, `litmus-packages/whenever/correlated.accept.json`, `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/missed-head.reject.json`, `litmus-packages/whenever/no-pair.accept.json`, `litmus-packages/whenever/pair.reject.json`, `litmus-packages/whenever/projected-gap.reject.json`, `litmus-packages/whenever/projected.accept.json`, `litmus-packages/whenever/shared-element.accept.json`, `litmus-packages/whenever/two-heads.accept.json` |
| `gen.whenever.coverage` | `litmus-packages/whenever/projected-query.reject.json`, `litmus-packages/whenever/after.reject.json`, `litmus-packages/whenever/chain-missing.reject.json`, `litmus-packages/whenever/chain.accept.json`, `litmus-packages/whenever/constructed-gap.reject.json`, `litmus-packages/whenever/constructed.accept.json`, `litmus-packages/whenever/diagonal.reject.json`, `litmus-packages/whenever/discard-only.reject.json`, `litmus-packages/whenever/enumerated.reject.json`, `litmus-packages/whenever/explicit.accept.json`, `litmus-packages/whenever/fixed-receiver.reject.json`, `litmus-packages/whenever/linear.accept.json`, `litmus-packages/whenever/missed-head.reject.json`, `litmus-packages/whenever/pair.reject.json`, `litmus-packages/whenever/projected-gap.reject.json`, `litmus-packages/whenever/projected.accept.json`, `litmus-packages/whenever/repaired.accept.json`, `litmus-packages/whenever/same-type.accept.json`, `litmus-packages/whenever/shared-element.accept.json`, `litmus-packages/whenever/too-strong.reject.json`, `litmus-packages/whenever/two-heads.accept.json` |
| `gen.whenever.use` | `litmus-packages/whenever/both-bounds.accept.json`, `litmus-packages/whenever/chain.accept.json`, `litmus-packages/whenever/future-type.accept.json`, `litmus-packages/whenever/implement.accept.json`, `litmus-packages/whenever/reverse.accept.json`, `litmus-packages/whenever/same-guards.accept.json`, `litmus-packages/whenever/separate-bounds.reject.json`, `litmus-packages/whenever/visit-explicit.accept.json`, `litmus-packages/whenever/visit.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The declaration exports its anchor, guard and members. Ordinary `where`, multi-parent traits, explicit implementations, coherence and the ban on specialization keep their meaning. |
| Contracts, logic and proofs | Check the full signature and each required proof. Call a law explicitly. Preserve the ordinary rules for unfolding, proof termination and defaults. A failed law blocks the implementation. |
| Ownership and permissions | Each method keeps its declared receiver mode, `needs`, `gives` and lifetime rules. Meeting a guard creates no permission. |
| Erasure and runtime behavior | A call uses the selected ordinary trait member. A proof erases. There is no dynamic test for trait availability. Ordinary runtime method evidence may still have to be passed. |
| Modules, compilation and caching | Export the obligations with the anchor. Track affected anchor and guard heads, including empty lookups, derive output and transitive requirements. Recheck after additions and removals, even across crates. A private body edit that leaves a checked signature intact need not repeat structural coverage. |
| C interoperability | No new C surface or ABI. |
| Diagnostics | For a missing provider show the anchor, the guard implementations, the uncovered head and sufficient bounds. For an overconstrained provider underline the extra bound. For a call with separate bounds suggest the named trait. For a dependency change identify the responsible anchor and newly applicable guard. |
| Trust model and Lean model | No additional trusted function or law. Elaboration must supply evidence that Core can check independently, including in a generic body. A coverage result by itself proves no user proposition. |

### Evidence and proof cycles

This preserves [RFC 0006](0006-code-organization.md)'s orphan test,
[RFC 0007](0007-generic-declarations.md)'s abstract checking,
[full implementation contracts](../decisions/impls-restate-full-trait-signatures.md)
and [structural head identity](../decisions/equal-structural-models.md).
[Elaboration supplies ordinary evidence](0089-impl-evidence.md). A
generic implementation must prove a law with the actual implementations
it names. The front end checks coverage alongside crate
coherence. Core checks the supplied evidence for each use. A missing
unused provider is a declaration error, and no program can cite coverage
itself as a proof term.

For example, suppose `Extra::bad` claims `@(0 === 1)`. A helper calling
it must request `K: Extra`. If the provider for `Key` uses `helper<Key>()`
to prove `bad`, the helper's explicit evidence refers back to the provider.
Reject the cycle under `core.check.generic-logic`, even if no caller uses
the law. Passing an ordinary `Base` dictionary does not carry a conditional
law. A helper that needs only the anchor remains usable.

## Alternatives

### Automatic use from separate bounds

In the [first review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109735255),
a `Visit<Q>` method receives `K: Base<Q>` while its enclosing
`impl<Q: Mark>` supplies the guard. The body sees both. The caller of
`visit` knows only `V: Visit<Q>` and cannot pass hidden `Extra<Q>`
evidence. In v1 the trait method must request `K: Extra<Q>` and the
query must satisfy `Mark`. An implementation of an unchanged third-party
interface cannot strengthen that method signature. Opening an existential
that carries only the anchor has the same limitation.

The [alternative of storing a guarded operation with the anchor](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109947849)
can handle these runtime calls. The [second review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109993878)
identifies the difficulty for laws. An operation taking arbitrary
`Self: Hash` and `Q: Hash` interfaces would have to prove trace agreement
for every such pair. Two constant traces can each respect equality and
still disagree. Coherent selection gives a unique implementation for a
source type. It gives no proof that an arbitrary interface over its model
equals that implementation. Different source types can share a model.
Putting an unproved law inside the anchor also creates a dependency
through helpers that receive the anchor alone.

### Uniform providers and evidence inversion

Consider a future `Borrow<[T]>` implementation for `Vec<T, A>` with a
suitable allocator `A`. Suppose both containers implement `Hash` for
`T: Hash`. A provider using `T: Hash`
can prove the trace law using those specific container implementations.
The coverage checker sees their shared prerequisite while matching
the two guard heads. A uniform operation given only `Vec<T, A>: Hash` and
`[T]: Hash` cannot recover that prerequisite from the two interfaces.

Recovering it at use sites would also require justifying the identity
of the reconstructed implementations. Leave that question to separate
work. The proposal keeps one provider per region. Restricting it to one
per anchor would also exclude the disjoint `Wrap<u32>` and `Wrap<bool>`
providers, even though both are ordinary coherent implementations.

### Other options

- **Optional compatibility traits** let a provider omit a proof until
  a consumer asks for it. This is the current library approach.
- **A required method with its own bound** can express a uniform runtime
  operation. It offers no separate implementation at each matching head
  or named bound for a group of methods and laws. A default helps only
  if the interface supplies enough information to write one.
- **Inferred implementation bounds** would let a change elsewhere silently
  narrow a provider. The compiler should instead suggest sufficient
  explicit bounds and show the case a stricter provider misses.

## Prior art

[Rust's Borrow](https://doc.rust-lang.org/std/borrow/trait.Borrow.html)
documents the equality, order and hashing agreements needed for borrowed
lookup. Proverb can ask for actual proofs. [Rust's Iterator](https://doc.rust-lang.org/std/iter/trait.Iterator.html)
and [GHC's constrained class methods](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/constrained_class_methods.html)
illustrate bounds on individual operations. The extra step here is a
separately named implementation obligation with an owner and a coverage
check across generic implementations.

## Unresolved questions

The [decision issue](../../issues/whenever-traits.md) awaits acceptance
of the proposal as a whole. The [review of generic coverage](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8110861772)
and the owner's choices resolve the following boundaries for v1.

- In the [nested example](../../litmus-packages/whenever/pair.reject.json)
  the region needs `Pair<T>: P` and `T: Allowed`. Only `Pair<u32>`
  implements P and only `bool` implements `Allowed`. Keep the symbolic
  bounds. Reject the missing provider even though specializing `T`
  could prove the case empty. More precise splitting needs a separate
  termination and cost argument.
- Guard visibility is checked at declaration. Library upgrades can be
  breaking. Incremental and clean builds must agree on the missing
  provider after an upgrade.
- Counted search for a parameter absent from the receiver remains
  outside v1. Its extension would require separate justification.

### Checks and implementation sequence

The 54 package cases are design fixtures. In scratch copies we replaced
conditional declarations with ordinary parameter bounds and supertraits
and ran `proverb check` through Core. All 25 positive controls checked.
The explicit `Visit` signature checked, the split signature failed at
the call, and the circular proof failed with P0326. Ordinary versions
can omit providers, so these checks cannot test mandatory coverage.
The driver also rejected a duplicate client provider with P0235 and
a `Discard`-only provider used with a linear query with P0225.

There are existing implementation gaps. The ordinary `BorrowEq` sketch
checks with the repeated model bounds. Omitting them passed `typecheck`
but failed `check` with P0300. Calling its generic proof member still
failed with [P0312](../../issues/borrowing-law-evidence.md). Resolve that
before migrating [std borrowing](https://github.com/nikhilgarg28/proverb/pull/913).
Projecting a query guard from a receiver alone also reached P0300.
Writing the query bound explicitly checked. A method-level `where` on
an implementation parameter independently triggers
[P0907](../../issues/trait-method-where-on-impl-parameter.md).

After acceptance, model coverage and its relationship to ordinary
evidence in Lean, then add grammar, formatting, checking and diagnostics
in build PRs. Run the actual package cases and compare fresh and
incremental checks when adding and removing a guard in a dependency.
Measure independent and correlated guard combinations. Exercise actual
lookup, incompatible traces and proof erasure before changing std.

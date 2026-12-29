# RFC 0182: Methods on proofs of declared propositions

- **Status:** proposed
- **Issue:** issues/proof-methods.md
- **Supersedes:** none
- **Depends on:** the proof argument rules of [RFC 0088](0088-proof-argument-inference.md), still proposed

## Summary

Let a library attach pure logic functions to proofs of a named proposition.
A client with evidence `sorted: @(Sorted(xs))` can type `sorted.` to
discover the available operations. The library writes the proof type
once. A method call passes the evidence as the first argument of a
logic function. No new proof principle or runtime representation is
needed.

This proposal extends inherent impl targets. It authorizes neither a
change to existing slice contracts nor a standard ordering API. The
[proposed rules](../../spec/182-proposed-proof-methods.md) work for a
library author's own propositions.

## Motivation

### A local comparison can rule out half a search space

Suppose a B+ tree leaf contains `[2, 4, 4, 9]`. The first position
with a key at least 4 is 1. Checking only that the key at a candidate
equals 4 would also accept position 2. A useful result is a proof about
**every** position on either side of the cut.

In the [worked example](../../litmus/proof-methods/sorted.accept.prvb),
`Sorted(xs)` on a logical list of natural numbers means
`xs[i] <= xs[j]` whenever `i <= j < length(xs)`. Think of `xs` as
the keys captured from one leaf. The library offers three operations.
Here `xs[i]` abbreviates a bounded `read_at`.

| Method on `sorted` | Caller supplies | Caller learns |
|---|---|---|
| `at(order, end)` | `i <= j`, `j < length(xs)` | `xs[i] <= xs[j]` |
| `prefix_lt(valid, small)` | `i < length(xs)`, `xs[i] < key` | Every position through `i` contains a key strictly below `key`. |
| `suffix_ge(valid, large)` | `i < length(xs)`, `key <= xs[i]` | Every in-bounds position from `i` contains a key at least `key`. |

A binary search can maintain two facts. Everything before `lo` is
smaller. Everything from `hi` is at least the target. When the midpoint
is smaller, `prefix_lt` establishes the new left fact for `lo = mid + 1`.
Otherwise `suffix_ge` establishes the new right fact for `hi = mid`.
The other fact is unchanged. At `lo == hi` these facts cover the list.
The caller still proves the midpoint bounds, the progress of the loop
and that the comparisons refer to the same list.

There is also a short certificate for an interior result. Given the
two adjacent comparisons `xs[i] < key <= xs[i + 1]`, the client proves
that the cut is exactly `i + 1`.

```proverb-loose
let here: @(i < length(xs)) = _;
let before = sorted.prefix_lt(here, small);
let after = sorted.suffix_ge(valid, large);
LowerBound::Split @ (_, |j, _lt| before(j, _), after)
```

At position zero the left region is empty. At the end the right region
is empty. Neither case needs an out-of-bounds neighbor. The fixture
proves the interior certificate only. It does not verify a search loop.
The [current slice API](../../std/slice/api.prvb) uses explicit
quantifiers and `binary_search` specifies the **last** matching element.
A lower bound is a different contract.

### Two copies and an unchanged prefix

In a page split and merge, `moved` relates the original suffix to the
right page, `joined` relates that page to the merged suffix, and
`kept` relates the two prefixes. With the range API from
[the slice proposal](https://github.com/nikhilgarg28/proverb/pull/962),
the client could write

```proverb-loose
let page = kept.join(moved.compose(joined));
let cell = page.at(inside);
```

Each call has a different job. The intermediate pages must agree, the
two ranges must touch on both sides, and the index must lie inside the
combined range. Physical read bounds still apply. A proof about an
earlier snapshot cannot silently stand for the current page.

### When are two sorting algorithms interchangeable?

For natural numbers, two sorted permutations of one input are the same
list. A library could offer `left_sorted.unique_order(right_sorted, perm)`
where `perm` relates the two results. The proof would need multiplicities.
For example, `[1, 1, 2]` and `[1, 2, 2]` have equal lengths and the same
members. For records ordered by a non-unique key, even a permutation
can reorder ties. Exact equality needs stronger hypotheses or a weaker
conclusion such as equality of key sequences. This is a possible library
theorem, with no special treatment by the compiler.

## Design

### Writing a method

```proverb-loose
impl<xs: List<Nat>> @(Sorted(xs)) {
    pub logic fn at<i: Nat, j: Nat>(
        self, order: @(i <= j), end: @(j < length(xs)),
    ) -> @(read_at(xs, i, _) <= read_at(xs, j, _)) {
        let Sorted::Pairs @ pairs = self;
        pairs(i, j, _)
    }
}
```

`self` is the proof. `xs` is the list it describes. The remaining
indices come from the two arguments. The proposed method is checked
like this ordinary lemma, shown with a local name for exposition.

```proverb-loose
pub logic fn at<xs: List<Nat>, i: Nat, j: Nat>(
    h: @(Sorted(xs)), order: @(i <= j), end: @(j < length(xs)),
) -> @(read_at(xs, i, _) <= read_at(xs, j, _)) {
    let Sorted::Pairs @ pairs = h;
    pairs(i, j, _)
}
```

`sorted.at(order, end)` selects this declaration before inference
fills the method arguments. A method body can use `self.at(...)` in
another lemma. In a `spec mod` the author can publish the signature
ending in `;` and supply the checked body in the matching `impl mod`
under RFC 0051. A caller needs access only to the public signature.

### A method can return a logical value

A caller with `h: @(Valid(xs, i))` knows which element to read.
The proof supplies the bound for the read. With the list API proposed
in [#993](https://github.com/nikhilgarg28/proverb/pull/993), the author
can write the condition using `xs.len()`. The [standalone
case](../../litmus-packages/proof-methods/read.accept.json) uses
`length(xs)` to isolate this feature on the current library.

```proverb-loose
prop Valid(xs: List<Nat>, i: Nat) {
    InBounds => { i < xs.len() }
}

impl<xs: List<Nat>, i: Nat> @(Valid(xs, i)) {
    logic fn value(self) -> Nat {
        let Valid::InBounds @ bound = self;
        read_at(xs, i, bound)
    }
}
```

`h.value()` is an ordinary logical `Nat`. One can use it in another
bound or compare it to a key. The value comes from `xs` and `i`, both
already named in the type. The proof contributes only a fact. A second
method on the same family can open `self.value()` in its defining module
and prove the equation. A free client uses `h.equation(end)`. Even a
free function in that same module cannot open the member body itself
(`logic.unfold.lookup`).

Consider instead `Present(x)` with an arm `At(i: Nat) => { i <= x }`.
A method can return `x`. It cannot unpack the proof and return `i`.
Both 0 and 1 can witness `Present(1)`, and the proofs are equal.
The existing rule `logic.prop.match.proof` rejects the attempted
extraction with P0232. A proof-only result rule would also exclude the
useful read above and would add no protection to this example.

### What lookup knows

1. Identify the declared proposition from the receiver's stated proof
   type. Read the resolved identity and arguments before erasure. Both
   `@Sorted(xs)` and `@(Sorted(xs))` carry that information.
2. Find a visible method by that declaration and the member name. The
   defining crate owns the method table. An unrelated proposition with
   exactly the same condition cannot inherit these methods.
3. Fix the impl parameters from the receiver and check the call under
   RFC 0088. The usual scope and type restrictions still apply. Some
   arguments legal on a proposition are illegal at a logic call. For `ab.compose(cd)`, if the receiver fixes the intermediate
   index to `b` and the second proof supplies `c`, require evidence
   that `c === b`. A failed obligation points at the second argument.
4. Keep the instantiated result for the next dot or a simple immutable
   binding. Refer to captured values even if the runtime place changes.
   This retention is for member lookup. It does not generally change
   inference through arbitrary untyped locals.

A result returning an abstract `p: Prop` and `h: @p` gives no declared
family for lookup. Neither does a call to an opaque `logic fn` returning
`Prop`. A library can keep such a predicate and publish a free theorem
that returns evidence of a named family. The method does not open the
predicate or grant access to its implementation.

### Cost and discovery

Index by declaration identity and member name with the existing
inherent member index. Record dependencies on the family, the selected
signature and failed lookups. Cache the instantiated result once per
call. Completion after `h.` can list visible signatures with the receiver
arguments substituted. It need not run the solver or guarantee that
the remaining obligations are provable. For an abstract proof, report
the type the caller actually has. For a mismatched state, display both
captured arguments and the equality still required.

## Rules

| Rule | Examples |
|---|---|
| `logic.proof.method` | `litmus-packages/proof-methods/uniform.accept.json`, `litmus-packages/proof-methods/uniform.reject.json`, `litmus-packages/proof-methods/owner.accept.json`, `litmus-packages/proof-methods/owner.reject.json` |
| `logic.proof.member` | `litmus-packages/proof-methods/result.accept.json`, `litmus-packages/proof-methods/result.reject.json`, `litmus-packages/proof-methods/index.accept.json`, `litmus-packages/proof-methods/read.accept.json`, `litmus-packages/proof-methods/witness.reject.json`, `litmus-packages/proof-methods/duplicate.accept.json`, `litmus-packages/proof-methods/duplicate.reject.json` |
| `logic.proof.result` | `litmus/proof-methods/saved.accept.prvb`, `litmus/proof-methods/saved.reject.prvb`, `litmus-packages/proof-methods/statement.accept.json`, `litmus-packages/proof-methods/statement.reject.json` |
| `logic.proof.lookup` | `litmus/proof-methods/head.accept.prvb`, `litmus/proof-methods/head.reject.prvb`, `litmus/proof-methods/fact.accept.prvb`, `litmus/proof-methods/fact.reject.prvb`, `litmus-packages/proof-methods/visibility.accept.json`, `litmus-packages/proof-methods/visibility.reject.json` |
| `logic.proof.apply` | `litmus/proof-methods/agreement.accept.prvb`, `litmus/proof-methods/agreement.reject.prvb`, `litmus/proof-methods/sorted.accept.prvb`, `litmus/proof-methods/sorted.reject.prvb`, `litmus-packages/proof-methods/free-open.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Extend inherent impl targets to uniform proofs. Keep existing type methods, trait lookup and ordinary function arity. |
| Contracts, logic and proofs | Check the corresponding free pure logic function. Usual proof irrelevance, witness scope, opacity and termination apply. A witness may not escape its proof. |
| Ownership and permissions | No automatic lending, mutable proof receivers or permission steps. |
| Erasure and runtime behavior | A logical use in a runtime function erases like the equivalent free function. |
| Modules, compilation and caching | Preserve RFC 0006 ownership and RFC 0073 duplicate checks. Use resolved identities even across aliases. |
| C interoperability | No ABI change. |
| Diagnostics | P0203 for a missing member, P0204 for a private one, P0219 for duplicates and the ordinary proof diagnostic for an unsatisfied obligation. |
| Trust model and Lean model | Lower to existing checked applications. No new kernel rule, axiom or trusted library body. |

## Alternatives

Free lemmas already work. They are also how downstream crates extend
a foreign family. Automatically considering every imported free lemma
would make completion and ambiguity depend on imports. An
`impl prop Sorted` shorthand could save a line but would need to say
which declaration binders are in scope. The explicit header is already
parseable and lets authors choose local names.

A wrapper with a proof field could own ordinary methods. It requires
packaging and unpacking every returned fact. Opening the arms of a
proposition is a separate [design question](../../issues/proposition-arm-unfolding.md).
No arm inspection is needed to select a method.

## Prior art

[Lean's generalized field notation](https://lean-lang.org/theorem_proving_in_lean4/Structures-and-Records/#generalized-field-notation)
uses the receiver's type to find declarations. For example,
`h₁.trans h₂` applies a theorem to equality evidence. This proposal
uses only a named proposition and the first argument. Proverb already
supports applying quantified evidence as a function. The method gives
a library a name for a checked elimination or composition step.

## Unresolved questions

The [decision issue](../../issues/proof-methods.md) records the choices.
I recommend the explicit uniform header and ordinary pure logic results.
Prototype `Sorted` with the three operations above. Test a subsequence
lemma and a join with an explicit boundary condition before adding
special cases for updates or removal. No existing decision is reversed.

The current parser accepts the method syntax. The compiler does not
yet check the receiver. Free-function versions of the sorted certificate,
the endpoint example and the returned fact checked on `6537054ed`.
Changing the strict comparison to a non-strict one or dropping the
endpoint equality failed with P0312. A saved proof checked against the
old value and failed against the replacement with P0200. The free logical read and its exact equation also
checked. Moving one position failed at the definition, and a constant
failed at the equation. The hidden witness failed with P0232. The
package fixtures are proposals.

A build should start with declaration indexing, then check calls and
captured results, then expose signatures to completion. Compare the
lowered proofs and erased code with free calls. Measure type checking
on identical chains and warm edits at several sizes, including an edit
that removes a public method and one that changes only a private body.
Verify that changing an unrelated family does not invalidate the chain.

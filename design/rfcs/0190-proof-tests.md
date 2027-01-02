# RFC 0190: Proof tests in module specs

- **Status:** proposed
- **Issue:** issues/proof-tests.md
- **Supersedes:** none

## Summary

An author writes a client program in a module spec. The implementation
copies the function, filling in just the proof blocks that say `todo`.
The compiler compares the two declarations and checks one ordinary
completed body. The proposed [rules](../../spec/190-proposed-proof-tests.md)
add a specific exception to the finality of spec bodies in RFC 0051.
Public contracts, public lemmas and ordinary tests keep their meanings.

## Motivation

A caller with room for one key asks for the minimum in an interval.
Checking that each returned key lies in the interval still admits an
empty answer. Even adding membership admits an empty answer. What
changed the [tree example](https://github.com/nikhilgarg28/proverb/blob/944ebe65e/examples/bplus/DIARY.md#the-first-eligible-keys)
was a client who could demand success by exhibiting an eligible key.
The public law had to account for a full buffer as well.

The five [working examples](https://github.com/nikhilgarg28/proverb/blob/944ebe65e/examples/PROGRAMS.md)
use disabled templates. A script checks the edits to ten functions.
It cannot tell what names resolve to and a normal build can bypass it.
The author should be able to own the calls, hypotheses and claims while
a contributor supplies the steps that connect them.

## Design

Here is the smallest example that uses an implementation helper.

```proverb-loose
pub spec mod m {
    pub fn get(x: u32) -> (r: u32) gives(@(r === x));

    #[proof_test]
    fn read(x: u32) {
        let y # (h) = get(x);
        prove!(y === x) by { todo };
    }
}
impl mod m {
    fn get(x: u32) -> (r: u32) gives(@(r === x)) { x }
    logic fn keep<a: Nat, b: Nat>(h: @(a === b)) -> @(a === b) { h }

    #[proof_test]
    fn read(x: u32) {
        let y # (h) = get(x);
        prove!(y === x) by { keep(h) };
    }
}
```

`keep` is deliberately trivial. In the tree, the analogous block
instantiates a universal guarantee, eliminates two constructors and
uses capacity to rule out one branch. The spec need not describe those
steps. It must still determine what the keys, result and claim mean.
This distinction matters. An opaque predicate whose implementation
returns `true` can make a proof vacuous. The tree now defines membership
in the spec itself.

The test has arbitrary parameters. Its ordinary commands can be
interleaved with claims. In particular, a claim between two writes
uses that point's version of each place. No positional convention
divides statements into inputs and outputs. No proof functions or
intermediate signatures are generated. A statement like
`prove!(y === x);` still asks for ordinary proof search. Even a test
whose claims all check that way has an identical copy in this design.

The author opts in on both declarations. Otherwise RFC 0051 makes a
spec body complete and forbids restating it. Outside the selected
blocks, compare spelling as well as syntax. This rule is intentionally
stricter than the signature comparison for ordinary open functions.
Changing a bound variable, switching a method, moving a claim or
adding a precondition is a visible spec edit. Ordinary formatting and
comments are free. An implementation-only name in a protected call is
an error even when both copies spell it the same way.

A function with `if cfg!(false) { prove!(P); }` could otherwise lose
its only goal before checking. Select the enclosing modules, then
inspect the raw test syntax and reject internal configuration. A claim
in a nested function also cannot satisfy the minimum. The ordinary
runtime-body exception for `unfold!` would let an implementation supply
the definition of a protected goal. Require the same restrictions on
opening definitions as in a signature. Replacements may open private
helpers. This still leaves the author responsible for giving predicates
a useful meaning and for ensuring that the hypotheses are satisfiable.

A test checks consequences within its module. A client that needs a
reusable fact should ask for a `gives` entry or a public logic function
that takes evidence and returns the desired proof. Keep an independent
package test for what can be derived with only those exports. A proof
test may rely on a private helper, so success alone does not show the
public interface suffices.

## Rules

These proposed rules amend the cases covered by `syntax.attr`,
`cfg.helpers`, `cfg.selection`, `mod.spec.items`,
`mod.spec.final`, `mod.spec.restate`, `mod.spec.closed` and
`mod.spec.complete`. The existing text stays in force until acceptance.

| Rule | Examples |
|---|---|
| `mod.spec.proof-test` | `litmus-packages/proof-tests/no-holes.accept.json`, `litmus-packages/proof-tests/missing.reject.json`, `litmus-packages/proof-tests/invoked.reject.json`, `litmus-packages/proof-tests/ordinary-name.accept.json`, `litmus-packages/proof-tests/nested-only.reject.json`, `litmus-packages/proof-tests/conditional.reject.json` |
| `mod.spec.proof-test.copy` | `litmus-packages/proof-tests/two-goals.accept.json`, `litmus-packages/proof-tests/weakened-goal.reject.json`, `litmus-packages/proof-tests/early-return.reject.json`, `litmus-packages/proof-tests/renamed.reject.json`, `litmus-packages/proof-tests/unfinished.reject.json`, `litmus-packages/proof-tests/nested-todo.reject.json`, `litmus-packages/proof-tests/changed-call.reject.json` |
| `mod.spec.proof-test.scope` | `litmus-packages/proof-tests/private-lemma.accept.json`, `litmus-packages/proof-tests/hidden-call.reject.json`, `litmus-packages/proof-tests/spec-body.accept.json`, `litmus-packages/proof-tests/hidden-body.reject.json` |
| `mod.spec.proof-test.check` | `litmus-packages/proof-tests/uses-claim.accept.json`, `litmus-packages/proof-tests/unproved.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Ordinary argument types, bounds and inference. Check protected expressions without taking constraints from replacements. |
| Contracts, logic and proofs | `needs` remains fixed. Every protected goal must check under the usual proof rules. The test cannot be called. A later claim can use the ordinary effect of an earlier proof. |
| Ownership and permissions | Check the commands and captures as ordinary code. Replacements have proof scope and cannot affect runtime state, permissions or caller control flow. |
| Erasure and runtime behavior | No registration with the test harness, entry point or code generation root. No run with invented values. |
| Modules, compilation and caching | Follow ordinary configuration of enclosing modules and completeness. Check both sides of the pairing on edits to either file. Keep private helper dependencies. |
| C interoperability | No ABI or header item. A call to an existing import retains its normal trust obligations. |
| Diagnostics | Show both source locations at a mismatch. On proof failure point to the replacement and its protected goal. Distinguish an incomplete module from a checked test. |
| Trust model and Lean model | No axiom, special tactic, new core construct or kernel rule. A completed body has the existing checking obligations. The source comparison belongs to the compiler. |

### Cost and invalidation

Use the existing item lookup. Walk the two syntax trees in lockstep
with an explicit stack, comparing each protected token once and marking
the roots of replacement blocks. Do not search for matching subsequences.
A swapped pair of similar goals is a mismatch at the first change.
The extra comparison takes linear time in source size and stack space
proportional to nesting depth. Reuse resolved selections for the scope
check. Ordinary type and proof checking retains its own costs.

Cache the completed check using both declarations and the normal
dependency keys. A changed private lemma can invalidate verification
without invalidating clients of an unchanged public interface. Include
a warm test that changes a goal, a copy, an import, a helper and then
restores them. Compare fresh and incremental outcomes. Benchmark one,
eight and sixty-four distinct claims, a last-token mismatch and a deeply
nested replacement. Also measure packages without tests. The normal
path must do no mutation work or repeated proof search.

### Testing the specification

An opt-in tool can check a baseline, then change one thing per fresh
copy. Keep client programs fixed. For a contract edit change the spec
and restated signature together. First check that the edited library
still verifies, then require the independent client's intended goal
to fail. A broken signature pair, parse error or unrelated failure
is an invalid experiment. For an implementation edit record separately
whether verification rejected it, a runtime oracle caught it or it
survived both. A surviving edit invites review since some edits preserve
behavior. These experiments supply evidence about the spec and never
supply evidence to a proof.

## Alternatives

* An ordinary complete spec body works today when the author also
  writes every proof. An ordinary private implementation test lets the
  contributor change both the claim and its evidence.
* Generating a helper per goal removes the duplicated commands but
  requires a specification of which live values, versions and proofs
  cross that generated signature. Copying keeps ordinary scope.
* Matching bytes is cheap and makes formatting part of the interface.
  Matching semantic equivalence would place verification work in the
  comparison and obscure exactly what the author froze.
* Public laws alone suffice for many small operations. They can
  require a substantial vocabulary for intermediate states. A private
  client can describe a sequence directly.

## Prior art

[IronSpec](https://github.com/GLaDOS-Michigan/IronSpec) uses specification
testing proofs and mutations to find missing or incorrect guarantees.
The [Kani proof harness](https://model-checking.github.io/kani/tutorial-first-steps.html)
puts an ordinary program around a property and symbolic inputs. Here
the function's parameters and preconditions supply inputs, and
Proverb verifies each assertion with its existing proof machinery.
Neither comparison supplies a rule for copying a Proverb module item.

## Unresolved questions

The [decision issue](../../issues/proof-tests.md) lists T1 through T5.
Accepting them together would authorize the specified scope, copy,
checking and cost rules. After acceptance, implement pairing and mismatch
diagnostics, then the resolution boundary and proof checking, then
incremental and erasure controls. Migrate the examples only after
the completed tests check and the negative controls fail independently.

The existing compiler checked the six positive fixtures with each
attribute and protected template removed, leaving an ordinary completed
function in the implementation. Removing the first proof from
`uses-claim` made its second statement fail. The copied bodies of
negative cases also check that way except for `unproved`, which fails
at the intended claim. This separates the new checks from ordinary
proof failure. A `return` inside a proof already fails under ordinary
rules, so it is deliberately absent as a new rejection case.
The proposed fixtures are paper cases. No compiler support for these
rules or automatic mutation is claimed.

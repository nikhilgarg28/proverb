# RFC 0131: `let` takes a proof apart in any function

- **Status:** accepted
- **Issue:** issues/let-takes-a-proof.md
- **Supersedes:** none

## Summary

`let Within::Is @ (low, high) = h;` names the parts of a proof. Until now it
could stand only where the code after it produces a proof. This RFC allows it
in every function, also one that runs, when it binds only proofs: the
proposition has one arm, and that arm has no witnesses.

## Motivation

A loop can keep what it knows in one declared proposition with many parts. To
use one part, code that runs has to call a lemma today:

```proverb-loose
logic fn starts_of(n: Nat, h: @Last(n)) -> @(starts(n)) {
    let Last::Is @ (_, starts, _) = h;
    starts
}

fn step(n: usize, h: @Last(n)) -> usize {
    let starts = starts_of(n, h);       // one lemma for each part
    ..
}
```

With the rule, `step` writes the `let` itself. The error for it, P0232, says
that a value cannot depend on which proof is given. Here no value can: after
the `let` there are only proofs, and proofs are gone at run time.

## Design

The rule is `logic.prop.match.let`. Each name is bound as by a `let` of its
own, to the proof that a match gives for that part:

```proverb-loose
let Within::Is @ (low, high) = h;
// means
let low: @(..) = match h { Within::Is @ (low, _) => low };
let high: @(..) = match h { Within::Is @ (_, high) => high };
```

Each of these matches produces a proof, so `logic.prop.match.proof` stays as
it is. No match gives a value, and Core needs no new form.

With a witness this reading fails: the proposition of a part mentions the
witness, which has no meaning outside the match. The code after the `let` is
then the arm of the match, and has to produce a proof. A caller that needs the
witness as a value returns it as a value (`logic.prop.witness`).

`match h { Within::Is @ _ => value }` stays P0232. It is an expression whose
value would come out of a match on a proof.

## Rules

| Rule | Examples |
|---|---|
| `logic.prop.match.let` | `litmus-packages/let-takes-a-proof/in-running-code.accept.json`, `litmus-packages/let-takes-a-proof/before-a-logical-value.accept.json`, `litmus-packages/let-takes-a-proof/with-a-witness.reject.json`, `litmus-packages/let-takes-a-proof/of-two-arms.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | Every part is a fact in scope, named or not, as in the arm of a match |
| Ownership and permissions | None. A proof can be used any number of times |
| Erasure and runtime behavior | None. The `let` leaves nothing at run time |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | P0232 is no longer reported for such a `let` |
| Trust model and Lean model | None. The kernel checks one match for each named part |

## Alternatives

- **Keep it to functions that give a proof.** Code that runs then calls a small
  lemma for each part.
- **Let Core match on a proof to produce a value** where the arm holds only
  proofs, as Lean does. This would also allow the `match` form, but RFC 0070
  decided against it: the kernels would need Lean's test for when it is safe.
- **Allow witnesses that the code after the `let` uses only in proofs.** Whether
  a program is accepted would then depend on every later use of the name.

## Prior art

Lean's `obtain ⟨a, b⟩ := h` works in a definition that produces a value only for
propositions like these, with one constructor that holds only proofs.

## Unresolved questions

None.

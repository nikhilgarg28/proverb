# RFC 0194: Probes, `...` and `todo!()`

- **Status:** proposed
- **Issue:** issues/probes-and-unwritten-parts.md
- **Supersedes:** none

## Summary

Three additions for writing a spec before, and apart from, its implementation:

- `#[probe]` marks a function that is checked and never runs. It states what a sequence of operations does, for all
  arguments.
- `...` in a spec stands for a proof that the implementation writes.
- `todo!()` stands for code that is not written yet. A dev build runs up to it and stops there.

The owner chose the three forms and their names, and that `...` stands only for proofs for now. This text works them out.
It covers the same ground as [RFC 0190](https://github.com/nikhilgarg28/proverb/pull/1000), a proposal that is not accepted,
and is meant to take its place. Accepting this RFC authorizes the rules of
[chapter 194](../../spec/194-proposed-probes.md) and the revisions listed at its end. Nothing here is implemented.

## Motivation

A contract says what one call does. Often the reader wants to know what several calls do together: after an insert and a
remove, a lookup finds nothing. Such a statement also tests the contracts. In
[PR 992](https://github.com/nikhilgarg28/proverb/pull/992) it could not be proved, because `remove` did not say that the key
is gone, and a `remove` that never removes met the same contract.

The person who writes the spec knows which calls and which claims matter. They often don't know which lemma proves a claim,
and should not have to. Today a body in a spec is final (`mod.spec.final`), so they must write each proof too. The five
programs of [PR 952](https://github.com/nikhilgarg28/proverb/pull/952) work around this with templates under `#[cfg(false)]`
and a script that compares them with copies in the implementation. A build does not run the script.

`#[test]` does not fit. A test takes no arguments, runs, and belongs to `cfg(test)`, so `proverb check` accepts a test with
a false claim in it.

## Design

### A probe

```proverb-loose
spec mod map {
    #[probe]
    fn erase_other<K: Copy + Key, V: Copy>(m: &mut [Slot<K, V>], k: K, v: V, other: K)
        needs(@(!full_for(snapshots(snap!(m)), k)), @(!(k == other)))
    {
        let () # (wrote, _) = put(&mut m, k, v);
        let _old # (_, keep) = remove(&mut m, other);
        let r # (read) = get(&m, k);
        prove!(r === Some(v)) by ...;
    }
}
```

The body is ordinary code, so a claim between two calls speaks of the state at that point. The compiler checks it like any
other body and then drops it: no code, no name, no fact for callers. A fact that callers need is a `gives` entry or a public
lemma.

A probe rests on the contracts of what it calls. If it can't be proved, a contract is too weak or the claim is wrong. It may
also stand in an ordinary module, for instance to check a library from another package.

In a spec, the parts outside the holes may not use what only the implementation declares (`test.probe.closed`), so the calls
and claims are ones the spec's reader can look up.

### A hole

`...` stands where a proof would: after `by`, as an argument, or as a `#` entry of a call. The implementation writes the function
again and puts a proof in each place:

```proverb-loose
impl mod map {
    #[probe]
    fn erase_other<K: Copy + Key, V: Copy>(m: &mut [Slot<K, V>], k: K, v: V, other: K)
        needs(@(!full_for(snapshots(snap!(m)), k)), @(!(k == other)))
    {
        let () # (wrote, _) = put(&mut m, k, v);
        let _old # (_, keep) = remove(&mut m, other);
        let r # (read) = get(&m, k);
        prove!(r === Some(v))
            by {
                let still = keep(model!(k), _, model!(v), wrote);
                read_after_write(snapshots(snap!(m)), model!(k), model!(v), model!(r), still, read)
            };
    }
}
```

The compiler compares the two and refuses any other difference, so the implementation can't weaken a claim or return early.
This follows `mod.spec.restate`, which has the implementation repeat a signature.

The names `wrote`, `keep` and `read` above are there only for the proof. A proof may need a fact or a state from between two
calls, and the implementation can't add a statement that names it. For now the spec has to (choice P7).

A probe with no hole is complete, and is written once.

A proof can't change what a program does or what a spec means. That is why a reader of the spec may skip a hole, and why the
form stops there: a hole in a `needs`, a type or a `gives` would be something the reader has to see.

`...` is not `_`. `_` asks the compiler to find the proof now. `...` leaves it to the implementation, which may well answer
with `_`.

### Code that is not ready

```proverb
fn half(x: u32) -> (r: u32) gives(@(r + r === x)) { todo!() }
```

`abort!()` already meets any contract, because it never returns. It needs `&Abort` in the signature, though, and unfinished
code should not change signatures. So `todo!()` needs no permission. The price is that a signature without `&Abort` is
not kept in a dev build, and so a release build refuses every `todo!()`.

There is no such form for a proof. A run-time failure can stand for missing code. Nothing at run time can stand for a
missing proof: with a wrong one, a read could leave its slice unnoticed.

## Rules

| Rule | Examples |
|---|---|
| `mod.spec.hole` | `litmus-packages/probes/private-lemma.accept.json`, `litmus-packages/probes/argument.accept.json`, `litmus-packages/probes/hole-for-a-value.reject.json`, `litmus-packages/probes/hole-in-a-contract.reject.json`, `litmus-packages/probes/hole-outside-a-spec.reject.json`, `litmus-packages/probes/hole-in-trusted.reject.json`, `litmus-packages/probes/entry.accept.json`, `litmus-packages/probes/claim-left-open.reject.json` |
| `mod.spec.hole.fill` | `litmus-packages/probes/private-lemma.accept.json`, `litmus-packages/probes/no-implementation.accept.json`, `litmus-packages/probes/weaker-claim.reject.json`, `litmus-packages/probes/early-return.reject.json`, `litmus-packages/probes/renamed.reject.json`, `litmus-packages/probes/left-open.reject.json`, `litmus-packages/probes/no-copy.reject.json`, `litmus-packages/probes/not-proved.reject.json` |
| `test.probe` | `litmus-packages/probes/complete-in-spec.accept.json`, `litmus-packages/probes/ordinary-module.accept.json`, `litmus-packages/probes/false-claim.reject.json`, `litmus-packages/probes/not-in-contract.reject.json`, `litmus-packages/probes/called.reject.json`, `litmus-packages/probes/no-claim.reject.json`, `litmus-packages/probes/configured-claim.reject.json`, `litmus-packages/probes/configured-out.reject.json`, `litmus-packages/probes/nested-claim.reject.json`, `litmus-packages/probes/complete-written-again.reject.json` |
| `test.probe.closed` | `litmus-packages/probes/hidden-call-in-ordinary-function.accept.json`, `litmus-packages/probes/hidden-call.reject.json`, `litmus-packages/probes/hidden-body.reject.json` |
| `ops.todo` | `litmus-packages/probes/todo-any-contract.accept.json`, `litmus-packages/probes/todo-in-logic.reject.json`, `litmus-packages/probes/todo-in-probe.reject.json` |

A package case can't ask for a release build, so the refusal there has no example. The build adds a driver test for it, and
one for the message and the exit status.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. A probe is in no interface, and a hole's type is known without its proof. |
| Contracts, logic and proofs | A probe exports nothing. A completed hole is an ordinary written proof. |
| Ownership and permissions | A probe's body obeys the ordinary rules, so a value that must be ended is ended in it. `todo!()` ends the process, so values that are still held stay as they are, as with `abort!()`. |
| Erasure and runtime behavior | A probe has no code. `todo!()` is a call that prints and does not return. |
| Modules, compilation and caching | A check of a function with holes depends on both blocks. An edit to a probe rechecks that probe alone, and never its module's callers. |
| C interoperability | None. |
| Diagnostics | A difference is shown at both places. A failed proof is shown at the proof, with the claim. |
| Trust model and Lean model | Holes and probes add no trust and no core construct. `todo!()` is a call of one trusted function of std, `std::ops::todo`, which only this form names. It enters the trust model as `trusted.todo`: it never returns. |

### What a probe does not show

- **What an undefined word means.** If a claim, a `needs` or a contract uses a logic function that the spec leaves without a
  body, the implementation defines it, and may define it as `true`. Then the probe holds and says nothing. This is so for
  every contract today. The spec prevents it by giving the body, or by a public lemma that a trivial definition fails.
- **That its `needs` can be met.** With a condition that nothing satisfies, every claim holds. A `#[test]` that makes the
  same calls on real values shows that the case exists.
- **That the calls return.** A claim holds on the paths that reach it. After a call that always aborts, anything can be
  proved.
- **That callers can prove the same.** The proof in a hole may use a private lemma. A probe in another package shows what
  the public contracts and lemmas are enough for.

## Alternatives

**Write only the proofs in the implementation, not the whole function.** That avoids the copy. It needs a way to say which
hole a proof is for, and the proof would use locals that its file does not show. The copy is longer and is ordinary code.

**`by { todo }`**, as in PR 952 and RFC 0190. The word is then a name in some places and a marker in one, and it reads like
`todo!()`, which means something else.

**`..` for a hole.** As an argument it is already a range. The owner prefers one symbol for everything that an
implementation adds. Structs keep `..` here, because holes are limited to proofs for now. If holes later cover more, `...`
can take the place of `..` in a struct too.

**`#[test(probe)]`.** The two share a word and little else: a test runs, takes no arguments and is skipped by a check.

**A copy of every probe**, with or without holes, as in RFC 0190. It protects nothing that the spec does not already fix.

**`todo!()` that needs `&Abort`.** Then each unfinished function changes its signature, and its callers' with it.

**Laws**, a convention for public lemmas that `search` can use together, came up in the same discussion. The owner left it
out of this RFC.

## Prior art

- [Kani](https://model-checking.github.io/kani/tutorial-first-steps.html) marks a proof harness with `#[kani::proof]`, an
  attribute of its own beside `#[test]`. Its inputs come from `kani::any()`; a probe has parameters.
- [IronSpec](https://github.com/GLaDOS-Michigan/IronSpec) checks specifications with proofs about uses of them, and by
  changing the specification to see whether a proof notices.
- Rust's [`todo!`](https://doc.rust-lang.org/std/macro.todo.html) has the type `!` and panics. A release build accepts it.

RFC 0190 worked out the comparison and which names a protected claim may use. This RFC takes both from it.

## Unresolved questions

The [decision issue](../../issues/probes-and-unwritten-parts.md) lists P1 to P7, each with a recommendation. The rules above
are what the recommendations say.

The build has four steps, each with its own tests: the token and the two forms in the parser and formatter; probes without
holes; the comparison and holes; `todo!()`. Then the five programs of PR 952 move from their templates to probes, and the
script goes away.

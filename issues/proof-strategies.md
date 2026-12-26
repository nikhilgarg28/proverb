# Proof strategies written in Proverb

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0101 (PR #502)
- **Blocks:** RFC 0101; a library of proof strategies in std; shorter proofs about code, such as the proved compiler stages of pull request 438
- **Rules:** `logic.prove.strategy`, `logic.prove.due`, `logic.strategy.goal`, `logic.strategy.term`, `logic.strategy.names`, `logic.strategy.equation`, `logic.strategy.steps`, `logic.strategy.search`, `logic.strategy.run`, `logic.strategy.crate`, `logic.strategy.erase`, `logic.prove`, `logic.rewrite.by`, `logic.hole`, `logic.hole.narrow`, `logic.unfold.scope`, `logic.unfold.open`, `logic.unfold.dependencies`, `ops.by`, `ops.by.operands`, `ops.by.prop`, `ops.match.exhaustive`, `mod.check`, `mod.prelude`, `mod.std.trusted`, `core.syntax.functions`, `logic.prove.procedure`

## Question

[RFC 0101](../design/rfcs/0101-proof-strategies.md) proposes that a proof
strategy is a `logic fn` from a goal to a proof or nothing. The owner has chosen
the recommended option each time, and accepted the RFC. S1 to S4 and S10 shape the public interface, so changing them later breaks people's strategies.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | What marks a strategy after `by`? `compute` and `linear` are strategies too | (a) its type, `Goal -> Option<Proof>`: `prove!(P) by \|g: Goal\| g.linear()`; (b) a word: `prove!(P) by strategy g => g.linear()`; (c) an attribute on the fn, which then gets the goal by itself: `prove!(P) by step(names)` | (a): no new word, and nothing else has that type |
| S2 | How does a proof ask for "whatever is due here"? | (a) `prove!(_) by ..`, as `assume!(_)` does; (b) the strategy stands where the proof is due, `let h: @(P) = \|g: Goal\| ..`; (c) the proposition is always written | (a) |
| S3 | How much of `Goal` and `Proof` is public? | (a) their fields are private: steps make them, `g.want()` and `g.facts()` read a goal; (b) all fields and forms are public, as in the spike | (a): the compiler can change them, and a wrong proof can only come from a bug in a step. The cost: a strategy can do only what some step does |
| S4 | May a strategy look inside a proposition? | (a) yes, by `match` on `Term`, with an arm for the forms not listed; (b) no, `Term` is closed and only steps look; (c) yes, and the list of forms never changes | (a) |
| S5 | Where may definitions and lemmas be named? | (a) only at the proof, with `names!(..)`, and passed on as a parameter; (b) in any strategy, so that one can bring its own lemmas | (a): the proof shows all it depends on, and (b) can be added later |
| S6 | Is the large search, `search`, one of the steps? | (a) yes, with its order left open; (b) no | (a): 24 of the spike's 60 proofs use it |
| S7 | What does a strategy return? | (a) `Option<Proof>`; the compiler's error shows the goal that the last step was left with; (b) `Result<Proof, Stuck>`, so that a strategy can write the message | (a) |
| S8 | May a crate run a strategy of another? | (a) yes: a crate's signature holds the bodies of its public logic fns, to run and not to open; (b) only strategies of std; (c) no, and std has built-in steps only; (d) those that their author marks `open` (RFC 0063), with the bodies kept beside the signature | (b) now, and (d) once `open logic fn` is accepted. With (a), a change to a private helper would recheck every crate that uses the first one |
| S9 | Which steps are written in Rust, inside the compiler? | (a) those that search or rewrite: `check`, `compute`, `linear`, `search`, `open`, `simplify`, `learn`, `substitute`; (b) only `check`, `compute`, `linear` and `search`; (c) as few as possible, `search` in Proverb too | (a): `simplify` in Rust took a proof from 6.9 to 5.0 ms. The cost: its source cannot be read in Proverb |
| S10 | What are the steps called? | (a) as in Lean, whatever the difference; (b) plain words, as in the spike: `auto`, `open`, `cases`, `both`, `given`, `known`; (c) as in Lean where a step does exactly the same, and otherwise a short imperative | (c), the owner's rule: `by_cases`, `intro`, `have`, `specialize` and `split` as in Lean; `simplify`, `learn`, `substitute`, `swap`, `open`, `search`, `check`, `and`, `linear`, `compute` and `or_else` |
| S11 | Accept RFC 0101? | accept; reject | accept: the owner did, once the other choices were made |
| S12 | What does `_` mean, once strategies exist? | (a) `prove!(_) by check`, where `check` is a step like the others; (b) a search of its own, with `check` a smaller step | (a): `_` then has one definition, and a strategy can end the way `_` would. A `check` that fails costs more than in (b), since it tries `linear` |

## Fixed by the owner

From the discussion on 2026-12-23 (UTC):

- `_` does not get more complex, because of compile time. Heavier search is
  asked for at the place that needs it.
- The programmer composes a library of procedures and controls the order, as
  with Lean's tactics.
- There is no new kind of function for it. The owner suggested a regular
  `logic fn` that is given the facts and the goal and returns a proof or none.

## Log

### 2026-12-23

Raised with the draft of RFC 0101. Pull request 455 is a spike of the design
with S3 (b), and pull request 445 one of `auto` alone.

A fresh review of the draft raised 15 points. It led to S8, to
`fact.specialize`, to the rule for cycles through names, and to a limit that
counts the work of the built-in steps. What the draft says about S9 and S10
came later and has had no review.

The owner read the draft and suggested moving common steps such as `simplify`
into Rust while keeping them in `std::proof`, and taking Lean's names. The
draft now does both, as S9 and S10. The owner also asked whether `_` should
search less once there is a library of steps. The draft leaves `_` as it is.

Of that text the owner said: "Everything else about your proposal is okay -
except maybe we should keep calling it simplify - all our names are
imperatives." S1 to S10 were therefore chosen as recommended, and what Lean
calls `simp` is `simplify` here. S11 stays open until the text has had its last
review.

The owner then asked to go through the choices one at a time, with examples and
alternatives. The answers:

- S1 (a). "Wait what's the difference between procedure and strategy? Aren't
  they both they same". They are, so `compute` and `linear` become ordinary
  strategies of std, and "procedure" goes. A strategy with more inputs than the
  goal is called in a closure. A logic fn that returns a strategy, for
  `by step(names!(..))`, was offered and left out.
- S2 (a), S3 (a) "for now", S4 (a), S5 (a), S7 (a).
- S6 (a), after asking how Lean copes with a new version that finds fewer proofs.
  A file of found proofs, kept with the source and readable by later versions, is
  left to another RFC.
- S8. "Doesn't this have consequences for compilation pipeline too? Because this
  makes cross crate compillation depend on lots of potentially internal code?" It
  does, and the recommendation changed from (a) to (d). The owner: "Yes we can take
  d but until that rfc lands we can stick with a more restrictive option say b".
- S9 (a).
- S10. "don't like long names like simplify facts and rewrite by facts", and "okay
  with lean names asking as our fn does exactly the same thing. If its slightly
  different we can do another name". That made (c), and gave most steps the names
  in the table. `and` is the owner's. The owner found `finish` wrong for a step
  that stands alone and suggested `claim`, which is the name of a type for
  permission over memory (RFC 0107). It is `check`, to which the owner agreed.
- S12 (a), when the same walk reached RFC 0104: "And _ is just check right", and "we
  have to define semantics of _ and ideally it should correspond to some operator".

A second fresh review read the text with these answers, together with RFC 0104. It
found no way to have a false proposition accepted. What it led to here: the type of
what follows `by` is found without regard to its place; parameters and locals hide
the names `check`, `compute` and `linear`; a declaration that depends on itself
through a run is an error too; the error of a run that finds nothing is a rule; four
decided examples would change and not one; and `ops.by.prop`, `mod.std.trusted` and
`core.syntax.functions` are amended. Nine examples were added.

The build found two rejected examples whose expected message no part of the
compiler gives, and their texts were changed; both are rejected as before.
`builds-a-goal.reject.json` expects what a struct literal without a hidden field
says elsewhere (`module-specs/struct-literal-outside.reject.json`), without the name
of the field, which is std's own. `symbol-as-a-name.reject.json` expects the types
of the whole list.

S11: asked "Do you accept RFCs 0101 and 0104?", with accept recommended for both, the
owner answered "Yep I accept all your recommendations". That also approved the two
messages above. With the RFC, `computation-opened-definitions` and its variants 2 to
4 no longer give a fn of their own the name `compute`.

### 2026-12-23, project thread "Build proof strategies"

RFC 0101 is built on branch `claude/project-thread-uwy26i`, PR 534.

The RFC leaves these to the build. Each was chosen as follows, for the owner to
review:

| Open point | Chosen |
|---|---|
| The forms of a `Term` that have no name | A last variant `Unlisted`, which only `std::proof` may name. A `match` elsewhere that has an arm for every named form is told that it lacks one for the rest |
| What a built-in step is to the kernel | An opaque definition with a fixed value (`None`, `false`, or its argument), so there is no new axiom, and nothing can be proved from what a step returns |
| The limit of a run | 4,000,000 units of work. An evaluation step is one, and a search for a hole is 1,000 and 10 for each node of the terms it reads. A run that only evaluates gets there in 0.3 s in a release build |
| The bounds of `search` | 12 rounds between two case splits, 6 splits deep, 400 facts in one branch, 128 goals on the way from the first to the one being tried, and 4,000 steps in all. A fact that no single call has all variables of is matched by at most 8 choices of calls that have them together |
| Error codes | P0327 for a `names!` that is misplaced or too long, and P0328 for a run that cannot go on: an unknown value, the limit, a body it may not read, or a proof of another goal. A run that finds nothing is P0312, as a hole is |
| `by compute` and `by linear` that fail | The error names the goal and the step, `cannot prove false by compute`, as `litmus-packages/code-organization/logical-prove.reject` decides. Any other strategy says that it found no proof, and shows the goal it was left with |
| Proofs in the signature of a logic fn | Each is held as a definition of its own beside the fn. A strategy can then prove one, and so can `_` |
| Type arguments in a `Term` | They are part of the `Symbol`, so `Call` has arguments that are values only. Two uses of a fn at different types have different symbols |
| A lemma that only a trait states | `names!` refuses it, both through a bound (`T::comm`) and where a type takes the trait's default. The rule allows it, as it allows any lemma that may be called, so this is still to build. Until then a call of it bound with `let` is a fact that a strategy has |
| The fields of a struct in an error | A strategy that fails shows `match a { .. }` for a field `a.left` that it opened, since the terms it works on do not hold the names of fields |
| Values of run-time code in an error | A value that the program does not name there is shown as what it is defined as, or as `_`: `xs[_] < 10`. A fact that says nothing of a named value is left out. Naming the variable that holds the value (`xs[i] < 10`) is still to build |
| A proof in a term, such as that `i` is in range in `xs[i]` | Which proof it is does not matter to any step. Where a step replaces `i`, the proof goes along |
| Incremental builds | A body records the logic fns that a strategy ran for it, and is checked again when the body of one changes |

### 2026-12-24, converting the compiler's test programs

Still to build: a strategy as an argument of a proof. `logic.prove.due` lets
`prove!(_) by f` stand wherever a hole may, but the type checker refuses it
there with P0270, "no proof is due here":

```proverb
fn f(h: @(forall |i: Nat| i < 5 ==> i < 9)) {
    let k: @(3 < 9) = h(3, prove!(_) by linear);
}
```

`h(3, _)` works. Until this does, bind the premise with `let` first.

### 2026-12-24, structs and tuples in a strategy

A step failed on most goals that read a field of a run-time struct or of a
tuple. Core reads a field by its name from a variable, and a step puts a call
where a variable was, as in `same(p).len`. Now the steps work on structs as the
kernel has them, nested pairs and projections of any term, and what they leave
to `check` and to the errors is written with the field names again.

The model of a run-time struct or enum, `ModelOf<S>`, is written out in the
same way. So `search` also proves a goal about an enum in a field from what is
known of the field, such as `pen_grey(p) === 0` from
`p.shade === Shade::Plain`.

What stays open, all of it about finding a proof, so no program is wrongly
accepted:

- `search` doesn't open a call under a field inside arithmetic. With
  `h: @(pair(a, b).0 + 1 === n)`, `g.search(names!(pair))` doesn't prove
  `a + 1 === n`, and `g.learn(names!(pair)).check()` does. A logical struct
  behaves the same.
- `search` takes the values for a `forall` from calls, so
  `forall |p: Span| p.from === n`, which has none, is not used. `h(p)` works.
- `search` doesn't try the values of a `bool` or an enum parameter: from
  `p(true)` and `p(false)` it doesn't find `p(b)`. An `if b` around two proofs
  works.
- An error writes a field of a logical struct as `match p { .. }`.

### 2026-12-26, `matches!` on a snapshot

With `s, t: Snap<E>` for an enum `E`, `e: @(s === t)` and
`h: @(matches!(t, E::Yes(_)))`, `g.search(names!())` proves
`matches!(s, E::Yes(_))`. `g.substitute().check()` and `_` don't, and the error
writes the goal as `..`. With `ModelOf<E>` in place of `Snap<E>`,
`g.substitute().check()` proves it. Such a `matches!` was refused (P0300) until
the snapshot types of RFC 0108 were built, so nothing worked before that stopped
working.

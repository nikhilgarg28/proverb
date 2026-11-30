# Working on this repository

Standing instructions for anyone, human or AI, who changes this repository.

## Who decides

Design decisions belong to the project's owner. Put a decision to them with
the options, a recommendation and what each costs, before it is written
into the specification or built. Findings that would change the
specification are recorded and raised; they are not applied on your own.

## The three artifacts

| | Role |
|---|---|
| `spec/` | What is intended |
| `lean/` | The precise version of the core's rules; the reference when the others disagree about a core program |
| `compiler/` | The only thing that reads source text, so the only test of elaboration |

A new feature goes into the Lean model first, with litmus and random
tests, then into the compiler. When the three disagree, the usual cause is
that the specification was vague or wrong; fix it there.

## Diagnostics

Error quality is a first-class requirement. The standard is the Rust
compiler's, and the aim is to beat it wherever a proof or a permission is
involved. Read [design/diagnostics.md](design/diagnostics.md) before
writing or changing any message. In short:

- say what is wrong, where, why the compiler believes it, and what to do;
- use only names the programmer wrote, never core syntax or invented names;
- for a proof that cannot be found, show the goal, the relevant facts and
  the gap;
- one mistake, one error;
- every diagnostic has a test of its rendered text;
- a rejection by the core checker is the compiler's bug and says so.

## Writing

- Documents are canonical. They describe the language as it is, not how it
  got there, and do not refer to other projects. History and reasons for
  change go in `CHANGELOG.md`; reasons for a decision go in `DECISIONS.md`;
  what is undecided goes in `OPEN.md`.
- A rule of the specification is `r[rule.id]` followed by a paragraph. The
  identifier is also the code of the error for breaking it.
- Prefer what is explicit to what is implicit, and a library to a language
  feature.

## Tests

- A litmus program that must be rejected is rejected for exactly one
  reason. If removing the rule it tests would still leave it rejected, it
  tests nothing.
- Check that tests can fail: weaken a rule and see that something notices.
- Nothing in `examples/` or `litmus/` has been run by a compiler until the
  compiler says otherwise. Do not describe unchecked code as checked.

## The Lean model

Lean 4.36.0, no dependencies. `cd lean && lake build litmus &&
./.lake/build/bin/litmus`. Definitions are total; there is no `sorry`.
What the model found and where it departs from the text is in
`lean/LOG.md`.

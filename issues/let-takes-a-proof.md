# Taking a proof apart with `let` in functions that run

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25 (RFC 0131)
- **Blocks:** the build of `logic.prop.match.let`
- **Rules:** `logic.prop.match.let`

## Question

May `let Small::Is @ (a, b) = h;` stand in a function that produces a value?

1. **Yes, when it names only proofs** (chosen): the proposition has one arm and
   that arm no witnesses.
2. Keep it to functions that give a proof. Code that runs calls a small lemma
   for each part of such a proof.

## Log

### 2026-12-25, project thread "Brainstorm compiler verification"
The verified name resolver keeps what it knows in declared propositions. Its
running functions needed a lemma for each proof that they took apart. The owner
chose option 1.

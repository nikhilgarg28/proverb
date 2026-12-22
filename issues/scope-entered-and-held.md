# What a `using` block knows, and RFC 0030's rules in the chapters

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0087, accepted 2026-12-22
- **Blocks:** RFC 0087; design PR #228; the build PR for `using` blocks through `Scope`
- **Rules:** `ops.using`, `ops.using.deed`, `gen.scope.tuple`, `life.lend`, `life.shared-model`, `core.check.enter.tuple`, `core.check.join`, `core.check.trait`, `perm.tuple`

## Question

[RFC 0087](../design/rfcs/0087-scope-entered-and-held.md) moves the
accepted rules of RFC 0030 into the chapters and adds what the owner
decided while they were built. The owner decided S1 to S3 and S7 on
2026-12-19. S4 to S6 were taken by the agent and logged for the owner's
review.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | What is `Scope`'s permission called, now that RFC 0080 renamed `Deed` to `Share`? | (a) `Held<k>`. (b) `Permit<k>`. (c) Keep `Deed<k>` | (a), chosen by the owner |
| S2 | How does a `using` block know what it entered, for example that `r` reads `n`? | (a) `Scope` states it: `logic fn entered(s, x)`, which `enter` gives. (b) An implementation may give more than the trait. (c) Leave it out | (a), chosen by the owner |
| S3 | `RefMut` has no model, so what does `LendingMut`'s `entered` say? | (a) `RefMut` keeps the model it began with, as `Ref` does. (b) `Scope` gains a `Seen<k>` type. (c) Drop `entered` for now | (a), chosen by the owner |
| S4 | Which classes does `Held<k>` have? | `?Discard + Fungible`, and `Alive<k>` is `Fungible` | the agent's choice, logged |
| S5 | What does an indexed associated type of a type parameter range over in the core? | its indices' model types, as the interface takes them | the agent's choice, logged |
| S6 | How is `lend`'s run time chosen? | by its declaration in `std::lifetime`, never by the caller's syntax | the agent's choice, logged |
| S7 | Are an associated type's logical arguments part of its type, so that `S::Inside<{k}>` and `S::Inside<{j}>` differ? | (a) Yes, in the type checker as in the core. (b) Ship without it: a generic scope works only with a fixed `Inside`. (c) Fill in the key for a `using` block's own types only | (a), chosen by the owner |
| S8 | How does a scope say that entering it needs exclusive access? | (a) A second trait, `ScopeMut`, whose `enter` takes `&mut self`. (b) One `Scope` with an associated borrow mode. (c) Only `x.lend_mut()` written in the head | (a), chosen by the owner |
| S9 | Which trait does a head use when its type implements both? | `ScopeMut` for a head written `&mut p`, and `Scope` otherwise | the agent's choice, logged |

## Log

### 2026-12-22

The owner accepted RFC 0087 on a decision card, S4 to S6 and S9 included:
`design/decisions/rfc-0087-accepted.md`.

Entering a stored `LendingMut` twice gave two live `RefMut`s to one place
in the build. The owner chose S8 (a) on a decision card in the same
thread: `design/decisions/scope-mut-second-trait.md`. This also answers
[scope-parent-mode](scope-parent-mode.md).

### 2026-12-19

The owner chose S1 (a), S2 (a) and S3 (a) on decision cards in the
thread "Build using blocks and Lend end to end". The decision records are
`design/decisions/scope-deed-renamed-held.md`,
`design/decisions/scope-states-what-was-entered.md` and
`design/decisions/refmut-keeps-its-starting-model.md`; S4 to S6 are
`scope-held-is-fungible.md`, `indexed-associated-indices-at-models.md`
and `lend-view-bound-by-declaration.md`. The owner chose S7 (a) later the
same day; its record is
`design/decisions/associated-index-arguments-are-identity.md`.

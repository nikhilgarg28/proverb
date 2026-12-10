# `unfold!` names a body, not an equation

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0046 on 2026-12-10, with U1 (a) and U2 (a), recorded on PR #160
- **Blocks:** RFC 0046; std's `Range` impls without copied bodies; migration of std's `unfold!` uses and `*_ok_eq` lemmas
- **Rules:** `logic.unfold.application`, `logic.unfold.scope`, `logic.unfold.open`, `logic.unfold.signature`, `logic.unfold.privacy`

## Scope

On 2026-12-10 the owner decided that `unfold!(f(args))` should be a
term for one layer of `f`'s body, usable inside propositions and
signatures, instead of a proof of `f(args) === body`. RFC 0008's access
rule stays as it is. Three consequences follow, and he agreed to all of
them:

- the equation `f(a) === unfold!(f(a))` holds by reflexivity;
- a fact is opened (or folded) where the expected type writes `unfold!`;
- an `unfold!` in a signature is expanded at the declaration, so callers
  see the body.

There is no new trust: elaboration expands every `unfold!` before the
kernel. [RFC 0046](../design/rfcs/0046-unfold-term.md) states the rules.
The questions below are the details left.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| U1 | How is the equation `f(a) === body` spelled? | (a) no dedicated form: `prove!(f(a) === unfold!(f(a)))`, or `_` where the goal is written; the search proves `e === unfold!(e)` by reflexivity; (b) a short form such as `unfold_eq!(f(a))` | (a): one construct; the goal says which application is opened |
| U2 | May a proof of the body stand where `@(f(a))` is expected (folding), as well as the reverse (opening)? | (a) both, each needing a written `unfold!` on one side; (b) opening only | (a): folding is the same rewrite reversed, and it lets `prove!(unfold!(p(n)))` prove `@(p(n))` |

## Log

### 2026-12-10, design PR

Owner's decision relayed by the coordinator: `unfold!` is a term;
equation by reflexivity; opening facts at an expected `unfold!`;
signatures may use it, expanded at declaration; no new trust. RFC 0046
drafted with U1 and U2 open. RFC 0008's package examples are migrated mechanically: every
`unfold!(X)` used as a proof becomes `prove!(X === unfold!(X))`
(50 files; `equation-not-truth.reject` keeps its bare `unfold!`).
Verdicts and expected errors are unchanged.

### 2026-12-10, review

A fresh review raised 16 points; all are addressed in the RFC, spec
chapter 22 and the examples. The main changes:

- only an `unfold!` written in the current declaration licenses opening
  or folding, so a proof routed through a callee opens nothing;
- the check order is a graph, so a cycle through a call is caught;
- signature positions now include parameters, and trait signatures have
  no context;
- a signature's fingerprint is its expansion;
- an `unfold!` inside a body is part of that body;
- the kernel wording now covers both pipelines;
- four migrated examples were adjusted so they keep testing what they
  tested.

RFC marked proposed.

### 2026-12-10, acceptance

The owner accepted RFC 0046 as recommended: U1 (a), no dedicated equation
form; U2 (a), facts both open and fold. Recorded on PR #160. The build
goes to agents 2 (typer) and 3 (elaboration), then std.

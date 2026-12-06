# The core trusts a checker of `linear` certificates

- **Kind:** task
- **Status:** later
- **Rules:** `logic.prove.procedure`, `logic.hole.linear`, `core.sound.kernel`

## Goal

No checker of `linear` certificates is trusted. The kernel checks every
certificate by evaluating a certificate checker written in the logic, whose
soundness is a checked proof in the standard library.

## What happens now

Nothing yet. Under [RFC 0014](../design/rfcs/0014-compile-time-language.md)
(H4), `linear` returns a certificate: a tree whose branches are case
distinctions and whose leaves are non-negative multipliers that combine the
facts into a false constant inequality. The kernel is meant to check it by
reflection: `check(p, c) == true` implies that the problem `p` has no
solution, proved once in the logic.

If that proof cannot be stated or proved when `linear` is built, the core
gets a certificate rule instead: a Rust checker of the certificate, and a
matching rule in the Lean model. That rule is trusted and is recorded in
`design/TRUST.md`. This issue is to remove it. It stays `later` until the
interim rule exists; if `linear` is built with the reflection proof, the
issue closes without work.

## Required behavior

- The standard library defines the problem, the certificate, `denote` and
  `check` as logical code, and proves the soundness lemma.
- A hole proved by `linear` produces a term that applies the lemma, which
  the kernel checks by evaluating `check` on literals.
- The certificate rule is removed from the core, the Lean model and
  `design/TRUST.md`.
- Certificates in RFC 0013's build store stay valid: the certificate format
  does not change, only how it is checked.

## What the logic needs

To be confirmed when the work starts:

- recursive `logic fn`s over a tree and over lists of pairs, with
  termination;
- induction over them in proofs;
- `Int` arithmetic lemmas: the sum of non-negative multiples of true
  inequalities is a true inequality;
- kernel evaluation of literal comparison, beside the addition,
  multiplication and subtraction the Rust kernel already evaluates.

## Out of scope

The procedure that finds certificates, and its budget.

## How it is verified

The fixtures of RFC 0014 give the same verdicts with the rule removed.
Random certificates, valid and corrupted, are checked by the kernel
through the lemma, with the same answers as the interim checker gave. The
time to check certificates in the repository's corpus is measured against
the interim rule.

## Log

### 2026-12-05, RFC 0014

Raised with RFC 0014 at the owner's request: an interim trusted rule is
acceptable if the soundness proof cannot be written yet, with an issue to
remove it.

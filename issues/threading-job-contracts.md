# Exposing a job's result contract at join

- **Kind:** decision
- **Status:** open
- **Blocks:** A precise public ThreadJob API and closure adapter
- **Rules:** `fn.closure.move.interface`, `fn.closure.move.needs`, `gen.assoc`, `logic.fn.opaque`

## Question

How should join expose facts relating an owned job's entry to its result,
including jobs supplied as move closures?

## Options

1. A named ThreadJob with Out, post, and run. Concrete jobs can implement it,
   but post is opaque to clients without exported lemmas and the current
   closure rule cannot synthesize its extra logic member.
2. A logically parameterized Out<entry: Snap<Self>> carrying proofs as
   fields. Associated logical parameters are allowed; dependent closure
   result inference and storage/result packaging still need validation.
3. A minimal one-method job interface initially, with an explicit named
   wrapper carrying result proofs when needed. Less automatic, narrower
   admission surface.

## Required examples

A zeroing job returns the actual allocation plus length/content evidence;
a client in another file uses those facts; a move closure exposes the same
contract or is explicitly rejected pending its adapter. Specify startup
rollback, fresh completion identity, exactly-once join, and failure returning
the live handle. ThreadRuntime and Worker supply no implicit roots.
Recommend validating a named wrapper first; do not present an unchecked
closure adapter as existing syntax.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

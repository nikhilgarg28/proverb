# Generated programs for comparing the stages

- **Kind:** task
- **Status:** open

## Goal

Programs, beyond the litmus programs and test cases, on which each stage
is compared with its Lean reference
([lean-references](../design/lean-references.md)).

## Required behavior

- Mutated litmus programs: cut, reordered, a token changed.
- Well-typed programs of the first slice: integers, `bool`, structs and
  enums, `if`, `match`, loops, calls, contracts over arithmetic; with
  arguments for each function, for comparing behaviour.
- Deterministic from a seed. Each pull request runs a fixed number from a
  fixed seed; a longer run is available on demand.
- A program on which a stage and its reference disagree is reduced and
  written out as a test case.
- Widened with each widening of elaboration.

## Out of scope

Programs with proof terms, until M5.

## Verification

The generated well-typed programs are accepted by the compiler's front
end; a stage changed to mistranslate one construct disagrees with its
reference on some generated program within the per-pull-request run.

## Log

### 2026-11-30, design/lean-references.md

Raised with the record. The mutated programs come first, with the
elaboration reference.

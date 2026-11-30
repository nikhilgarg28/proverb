# Both checkers report the rule that rejected

- **Kind:** task
- **Status:** open
- **Blocks:** the single-reason audit

## Goal

The Lean checker and the compiler's core checker each report the identifier of the rule a rejection came from, and can be run with one named rule switched off.

## Required behavior

- The comparison of the two checkers compares rules, not only verdicts.
- For each rejected example, switching off the rule it cites makes it accepted.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

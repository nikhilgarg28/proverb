# Reconcile threading with the contracts and fungibility decision

- **Kind:** task
- **Status:** later
- **Blocks:** adopting new permission lookup or entry restrictions in threading contracts
- **Rules:** `fn.contract.discharge`, `perm.find`, `perm.state.choose`, `perm.rules.validate-two`

## Goal

Keep a single owner decision for fungibility, permission selection, and
what needs/gives may contain. It is tracked by
[issues/fungible-contracts.md in PR #46](https://github.com/nikhilgarg28/proverb/blob/fungible-contracts-design/issues/fungible-contracts.md).
This file preserves its path/history and tracks threading integration only;
it is not a second decision or an acceptance of that RFC.

## Required behavior

Until that decision is accepted, keep the current exact-type ambiguity
rules and explicit arguments. Do not infer adoption from an open PR.
After a decision, reconcile the threading sketches with the selected rules:

- Entry types and indices must meet the adopted determination requirements.
  This includes Access, weighted shares, ranges, and Scope tokens.
- Nonfungible state moves to ordinary parameters/results if that is selected.
  General ledger entries are still selected and unpacked explicitly.
- If lookup chooses among agreeing candidates, distinguish selection from
  proof transport; do not invent equality facts or an implicit lemma call.
- Snapshot equality never duplicates ownership, proves token distinctness,
  or authorizes consuming the same permission twice.
- Root/allocator contracts follow the accepted capability portion of #46,
  including how services can obtain authority without duplicating a root.

## Verification

Check agreeing shares, unequal Budget states, explicit selection, aliases,
duplicate consumption, and cross-module proof use against the accepted
version of #46. Preserve current decided examples until their changes are
authorized there. This task does not implement lookup, alter the normative
rules, or decide any of #46's open options.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-02, structural consolidation

Verified that PR #46 explicitly covers this issue's alternatives, including
its third option. Redirected the owner decision there and retained this path
as a later threading-integration task, preserving the original log. This is
administrative deduplication, not acceptance or rejection of fungibility.

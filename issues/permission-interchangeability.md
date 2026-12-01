# Choosing between permissions with agreeing snapshots

- **Kind:** decision
- **Status:** open
- **Blocks:** Any relaxation of exact-type permission lookup ambiguity
- **Rules:** `fn.contract.discharge`, `perm.find`, `perm.state.choose`, `perm.rules.validate-two`

## Question

May implicit lookup choose among several permissions of one type when a
checked law proves that coexisting values have equal snapshots?

## Options

1. Keep the current rule: ambiguous matches require an explicit argument.
   This is sufficient for threading and remains the baseline.
2. Admit an Interchangeable law for selected types and teach lookup to apply
   its equality evidence when selecting a candidate. Investigate separately;
   it changes elaboration and proof obligations, not just library spelling.
3. Require every implicitly selected permission type to satisfy that law,
   passing other permission-bearing data explicitly. This is a wider change
   to existing APIs, including Budget in perm.state.choose.

## Boundaries

Exclusive roots need fresh identities and an exclusivity proof. Share-like
permissions put weight in their indices and prove agreement of any remaining
state. Pure duplicable knowledge is a proposition. General existential ledger
entries are selected explicitly by index/membership and unpacked first.

Snapshot equality does not duplicate ownership, discharge a distinctness
condition, or authorize consuming one token twice. A law over shared borrows
must work for the actual coexistence/aliasing conditions the checker uses.
If a candidate is chosen, facts about another candidate must be transported
by the proved equality; merely choosing a different symbolic value is wrong.

The existing ambiguity examples retain their verdicts in this PR. Test the
new rule, if accepted, with agreeing fractions, unequal Budget states,
explicit choice, aliased borrows, and duplicate consumption.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

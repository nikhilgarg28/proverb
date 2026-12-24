# Investigate relaxing the generic recursion restriction

- **Kind:** design
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, accepting RFC 0124
- **Rules:** `gen.compile`

## Scope

Investigate whether a more precise static analysis can accept useful
recursive generic programs rejected by the conservative rule accepted in
[generic-core decision G4](core-generics-choices.md). The current decision
rejects type-growing recursive cycles in both development and release
builds. It remains in force while this investigation is deferred; this
issue does not block the current end-to-end generics milestone.

Ordinary recursion at unchanged type arguments is already allowed. A call
chain such as `nest<T>` to `nest<Wrap<T>>` has an unbounded family of
specialized instances, even if each execution decreases a runtime counter.
More precise analysis might instead recognize finite patterns that the
conservative approximation rejects, such as growth cancelled by later
unwrapping. Find concrete, well-typed examples and establish their actual
instance sets before proposing any new acceptance rule.

## Questions to answer

- Which useful finite programs does the validated initial rule reject?
  Include indirect calls, trait dispatch, trait arguments and member-owned
  type parameters, not only direct recursive functions.
- Can a more precise, terminating analysis admit these programs while
  retaining predictable compilation, modular checking and the same accepted
  programs in development and release builds? Measure the analysis cost.
- How does the proposed criterion compose with associated-type
  normalization and bound resolution? Their termination is separately
  governed by G8; accepting G4 does not settle it.
- What proof and rejection coverage establish that admitted programs have
  finite specialization? Validate the criterion independently in Lean and
  Rust, including counterexamples to plausible weaker criteria.

Any proposed change needs an owner decision and a numbered RFC with
accepted/rejected examples and compile-time measurements. A depth budget
or release dictionary fallback would change the accepted policy and must
be proposed explicitly; neither is authorized by opening this issue.

## Log

### 2026-12-02, owner requests a follow-up while accepting G4 A

The owner accepted conservative static rejection for the current milestone
and asked to create an issue about potentially relaxing it someday.
Recorded this as unscheduled design work, without adopting a relaxation or
delaying the current generic-core section.

### 2026-12-24, a proposal

The owner chose iterator adapters that pass their inner iterator's `fold` a closure
of their own, as in Rust, and today's rule rejects them.
[RFC 0124](../design/rfcs/0124-growing-generic-calls.md) proposes to
limit how deep the types that a program needs may nest instead. Its choices are in
[growing-generic-calls](growing-generic-calls.md). This issue closes if the owner
accepts it.

### 2026-12-24, closed

The owner accepted RFC 0124.

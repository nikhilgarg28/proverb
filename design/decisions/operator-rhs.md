# Generic operators select a unique bound using the right operand and preserve the member contract

- **Date (UTC):** 2026-12-19 06:05Z
- **Rules or area:** Generic operators, method contracts
- **Source:** Owner approval in the review of #251, 2026-12-19
- **Serves:** —
- **Recorded in:** PR #251 and its follow-up
- **Audit:** —

The standard operator trait and receiver determine candidates. If several
bounds apply, use the right operand type to select a unique application.
Reject unresolved ties. Keep the member's argument modes, output, needs and
gives. An explicit proof argument uses the method form. A let binding can
name the outermost call's proofs. Concrete overloads are separate work.

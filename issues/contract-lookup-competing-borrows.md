# Deterministic lookup with competing contract borrows

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner decision on 2026-12-06
- **Blocks:** implicit contract lookup when multiple entries compete for one place
- **Rules:** `fn.contract.find`, `fn.contract.find.choice`, `fn.contract.explicit.named`

## Question

`fn update() needs(view: &P, edit: &mut P)` has two omitted entries. A
caller holds an older shared-only `old` and a newer exclusive `recent`,
both of the exact fungible type `P`. Ordinary priority would borrow
`recent` for `view`. That borrow then prevents using `recent` for `edit`,
leaving a solvable assignment that the ordinary order does not find.

- **Declaration order with explicit arguments reserved first.** Reserve
  caller-written permission operands, then check omitted entries in
  declaration order. The bare call above rejects. The caller can write
  `update() # {edit: &mut recent}`, and `view` then finds `old`.
- **Find a jointly satisfiable assignment.** The bare call above can
  accept. Selecting one place can require revisiting an earlier choice or
  analyzing alternatives, including each place's overlap relations and
  types that refer to earlier entries.

Recommend explicit reservations and declaration order. It preserves
caller's choices and keeps lookup predictable when a call depends on
earlier entries. Do not infer indices from the ambient scope in either
case.

## Decision

Reserve explicitly supplied places first and resolve omitted arguments in
declaration order. Each selected borrow restricts later eligibility. A
failed lookup does not reconsider earlier selections.

## Log

### 2026-12-06, RFC 0003 adversarial review

Raised after distinguishing individual exact-type eligibility from
simultaneous eligibility for a whole call. Ordinary checking still rejects
overlapping exclusive borrows in either option.

### 2026-12-06, owner decision

The owner selected explicit reservations followed by declaration order.

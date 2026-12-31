# What must Core check when a trait value is opened?

- **Kind:** decision
- **Status:** open
- **Blocks:** revision of proposed RFC 0069 (#205), indexed and Copy binder work from #206
- **Rules:** `core.any.type`, `core.any.construct`, `core.any.open`, `core.any.held`, `core.any.kernel`, `core.check.evidence`

## Question

Can we retain the snapshot choice B1 and check the associated equalities
of a witness in Core as well as in the type checker? The latter revisits
B2. Neither change is part of the initial Any build.

## Evidence and options

[The old proposal](https://github.com/nikhilgarg28/proverb/pull/205)
records two owner preferences. It leaves the equalities in the text of
chapter 25 while saying only the type checker enforces them.

- B1 lets two run-time snapshots have the same kernel type when only
  bound indices differ. Preserve that intent only if construction,
  permission checks, opening and witness selection still distinguish
  the indices. The [Phantom decision](../design/decisions/trait-value-carrying-permission-is-phantom.md)
  removed the separate logical form on which #206 relied. Update
  `core.any.held` to reflect that decision first. Compare the proof
  obligations for differing indices before sharing snapshots. The
  alternative is to include them in the snapshot type as well, which
  requires a change to kernel typing.
- B2 puts equalities in the type checker alone. Current Core has
  `Bound.bindings` and checks evidence for each witness. Chapter 25
  explicitly requires the equalities at construction. Retaining B2 would
  require stating which guarantees an independently checked Core program
  can rely on and how they are established. Prefer carrying the equalities
  through the binder when Core relies on them. Test a witness whose trait
  is right but whose associated type is wrong, directly in Lean and Rust.
- Copy is independent. Keep it explicit in binder identity and require
  the witness to satisfy it. Reject Copy with ?Discard. Check opening,
  substitution, nested binders, erasure and instance collection before
  changing the serialized form.

## Log

### 2026-12-26, recovery review

RFC 0069 stays proposed. The owner requested review against current main
before acceptance. No interpretation of B1 or B2 was changed.

### 2026-12-27, review of #923

The owner confirmed checking associated equalities in both layers if
Core already performs the same check for other types. It does.
`Impls::meets_at` checks the associated types of an ordinary trait
bound after normalization. Keep the existing chapter 25 requirement
for Any witnesses, including an independent Core rejection test.
This settles B2 for the current build. B1 and Copy remain proposed.

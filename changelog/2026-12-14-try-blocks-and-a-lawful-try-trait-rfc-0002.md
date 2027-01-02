# Try blocks and a lawful Try trait (RFC 0002)

2026-12-14

- `try { body }` is a local destination for `?`: its tail is wrapped with
  the carrier's `Try::from_output`, an early `?` builds it with
  `Try::from_residual`, and the carrier type comes from an annotation
  (`ops.try.block`, `ops.try.target`). Operand and destination must have
  the same residual type; nothing converts errors (`ops.try.residual`).
- `std::ops::Try` declares `Output`, `Residual`, a logical `view` from the
  carrier's model to the model of `Branch<Output, Residual>`, and
  `branch`/`from_output`/`from_residual`, each checked against `view`
  (`ops.try.trait`, `ops.try.laws`). Option breaks with `NoneResidual`,
  Result with `ResultResidual<E>` (`ops.try.standard`).
- A live linear value no longer forbids `?` outright: an exit must consume
  or transfer what the scopes it leaves still own (`ops.try.linear`,
  `ops.try.cleanup`, `ops.try.join`).

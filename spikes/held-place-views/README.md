# Can lending and initialization share the same rule for releasing a place?

The experiment puts a single-field wrapper around a held T in the Lean
model and reuses the release theorem for partial values. Run from
`lean/` with the repository's Lean toolchain.

```sh
lake build Proverb.Partial
lake env lean ../spikes/held-place-views/Wrapper.lean
```

Yes, if the defining scope authorizes the view and the representation
is transparent. The theorem needs the conversion's domain, the two
directions on snapshots, and preservation of representation and holdings.
In this experiment the domain is all T, and releasing a mutable wrapper
returns its final field. No value of T may be forgotten through the
wrapper. A second theorem chains two ordinary loans from a full slot
through its payload to the wrapper. Each is released in reverse order.

A subtype of positive numbers gives a counterexample. A zero cannot enter
the wrapper while preserving its contents. In the other direction, even
starting from a valid wrapper, an unrestricted mutable loan of the number
could write zero. The shared projection is sound since a shared loan
cannot change the number. The proofs use equal size and alignment
throughout.

The wrapper layout is a hypothesis. This experiment does not inspect a
target ABI, validate a source declaration, create a reference, or grant
a lifetime. The existing hold must keep the original storage inaccessible
to conflicting accesses until release.

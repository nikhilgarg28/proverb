# The three statements for `Box`, `Arc` and `Weak` (trial for RFC 0193)

- Checked on 2026-12-29 with the compiler of PR 864 (3fb1050a82) and `--std` on a copy of its std with these files.
- `owning.prvb`: `away`, `is_a`, `Types`. `traits.txt`: the three traits `Over`, `Sole`, `Still` as they should be declared. No compiler can declare them yet: a trait's proofs can't name an associated type of the trait's own parameter.
- `boxed_impl.prvb`: `over`, `sole`, `still` of `Full<T>` as plain functions. `sync/arc_impl.prvb`: `over`, `still` of `Owns<T>` and `Waits<T>`. `sync/owned.prvb` has the parts.
- `sync/handles.prvb`, `sync/counting.prvb`: `Part::owns` leaves out the value for a weak claim (`owning`).
- Not tried: `Vec`'s `Live<T>`, `Atomic`'s `Shared<T>`, the fractions of `Grant`.

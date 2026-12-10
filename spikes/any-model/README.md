# Spike: a transparent model for trait values

Question: can `ModelOf<Any<|S: B| Body>>` be a logical trait value that
logic code takes apart, as `Held` already is (RFC 0012, `gen.any.held`),
instead of an opaque type (`gen.any.model`)?

`AnyModel.lean` is one file, checked with `lean AnyModel.lean` (Lean
4.36.0). It mirrors two facts of the chapter 13 kernel: a type variable and
its model are in `Sort 1`, and a declared inductive type is in `Sort 1` with
fields of sort at most 1.

What it shows:

1. The direct reading, a pair of a model type, its logic members and the
   body, is forced into `Type 1`. A logical container over `Type` cannot
   hold it (`Vec<AnyGauge>`), and a type that contains one cannot be hidden
   in another (`Logged<AnyHandler>`).
2. For a fixed program the model is an ordinary inductive type in `Type`:
   one case per hidden type. A forwarding implementation's logic member, an
   invariant over stored trait values and the forwarded contract are all
   definable and provable.
3. Storing the logic members beside the value and forcing the pair into
   `Type` is rejected (non-positive), so the members must be determined by
   the hidden type.

Nothing outside `spikes/` depends on this.

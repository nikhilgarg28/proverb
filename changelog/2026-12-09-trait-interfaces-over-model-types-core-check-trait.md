# Trait interfaces over model types (`core.check.trait`)

2026-12-09

- A trait's logical members see each type by its model: an
  implementation's witness has the interface at the model types of its
  receiver, arguments and associated types, so `impl Add for u32` states
  `add_ok` over `Nat`. Structs and enums name their model inductive.
- A type parameter brings a model type variable and a model function
  besides its snapshot type, which instantiation replaces by the argument's
  model type and model, so a member contract over `ModelOf<Self>` holds at
  `u32` as a statement about `Nat`.
- An implementation's function matches its member's contract up to
  conversion, so it may restate the contract with logic fns unfolded
  (`gen.trait.contract.restate`, RFC 0041).

# Laws may name a value's model and a const parameter (RFC 0220, accepted)

2026-12-31

- The core's interface of a trait may take the model function of each type that its laws name, and the trait's const parameters
  (`core.check.trait`). So `Structural` can be declared, and a trait with `const N` can have laws, which hold for every `N`.
- An implementation whose model needs its own type's law is refused.

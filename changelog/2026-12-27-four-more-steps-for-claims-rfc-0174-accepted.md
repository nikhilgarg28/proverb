# Four more steps for claims (RFC 0174, accepted)

2026-12-27

- A claim to nothing can be made and given up, an exchange may use a claim that is only lent, and a lent claim to a state
  lends its stake (`corp.trait`, `corp.claim`, `env.birth`). Authors of types such as `Arc` need these.
- On x86-64, a fence for the compiler alone keeps a `Relaxed` read before later stores (`trusted.atomics`).

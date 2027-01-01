# Generics and Proverb types that implement Rust traits are designed before either is built

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:45Z
- **Rules or area:** RFC 0234, which is a draft
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "My instinct is that we should first figure out how to solve generics and rust traits being impl by proverb types before we started building anything", in reply to a plan with two RFCs, where the first had only Rust types as arguments and would be built first
- **Serves:** the first part isn't built in a way that the second has to undo
- **Recorded in:** RFC 0234, issue `rust-type-parameters`
- **Audit:** decided is the order of work. How the second part works isn't

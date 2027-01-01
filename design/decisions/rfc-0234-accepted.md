# RFC 0234 is accepted: generic Rust functions and types, and program types that implement Rust traits

- **Aliases:** —
- **Date (UTC):** 2027-01-01 01:40Z
- **Rules or area:** all rules of chapter 234, and the rules of RFC 0228 that it changes
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Sure - we can have rust Type depend on ?Discard and ?Send or more relevant defaults. And yes this makes sense. You should assume dependency over cell and ref work and continue building on top if possible, maybe with short term scaffolds if needed", in reply to "Do you accept RFC 0234, with both of these?", where the two were `rust::prelude::Rust` and that `T: Type` alone is enough
- **Serves:** more of Rust can be called from Proverb, and the result is sound
- **Recorded in:** RFC 0234, issue `rust-type-parameters`
- **Audit:** it is built on RFCs 0217, 0227 and 0229 before they are on main, with scaffolds where needed. That the bound `Type` brings the two marks was written into the rules after the acceptance

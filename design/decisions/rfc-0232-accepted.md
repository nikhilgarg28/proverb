# RFC 0232 is accepted: 128-bit integers, arrays and `!` cross from Rust

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:03Z
- **Rules or area:** `rust.types.wide`, `rust.types.arrays`, `rust.never`
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop": "Yes sounds good. Also for type params, one idea is to expose it as generic fn in proverb but would trait RustType or something and compiler can figure out what types should be rust types", in reply to "Do you accept RFC 0232 with all four additions, on that condition?"
- **Serves:** more functions of Rust crates can be called
- **Recorded in:** RFC 0232, issues `more-rust-functions` and `rust-type-parameters`
- **Audit:** the condition was a second review that finds nothing that changes the design. That review changed the rule for `!`, so that no function that crosses today is lost, and the wording of the other two. Its other findings were about the fourth addition, type parameters, which is out of the RFC because of the idea in the same message

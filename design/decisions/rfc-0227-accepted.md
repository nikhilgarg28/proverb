# RFC 0227 accepted: `&'a T` and `&'a mut T` are types with Rust's meaning, and the only references

- **Aliases:** —
- **Date (UTC):** 2027-01-01 00:42Z
- **Rules or area:** `refs.type`, `refs.value`, `refs.lifetime`, `refs.alive`, `refs.alive.trait`, `refs.closure`, `refs.fn-pointer`, `refs.fn-pointer.extern`, `refs.end`, `refs.use`, `refs.share`, `refs.early`, `refs.shorter`, `refs.part`, `refs.final`, `refs.final.rules`, `refs.lower`, `core.check.join.release`, `core.check.fn-address.lifetime`
- **Source:** Nikhil, in the project's thread on the language audit: "Yes I do, start the impl", when asked "Do you accept RFC 0227 and RFC 0229, including those changes to the existing test programs, so that I can start step 1?". The change to the existing test programs: about 1,900 decided programs in `litmus/` and `litmus-packages/` may be rewritten to the new syntax. Their outcomes stay, except for those that the two RFCs list, where some refused programs are accepted, as in Rust
- **Serves:** differing from Rust only where that is a clear gain
- **Recorded in:** RFC 0227, issues/references-with-lifetimes.md
- **Audit:** Builds on [the six choices](references-as-in-rust.md) and [`alias!` anywhere](alias-may-be-written-anywhere.md). Reverses [explicit-lending](explicit-lending.md) for borrows alone, and [refmut-keeps-its-starting-model](refmut-keeps-its-starting-model.md), once built

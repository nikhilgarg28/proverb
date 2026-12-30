# Do enums, tags and fields take the space that they take in Rust?

- **Kind:** decision
- **Status:** open
- **Blocks:** [the build](spare-values-build.md)
- **Rules:** `layout.spare`, `layout.spare.declare`, `layout.spare.param`, `layout.order`, `layout.enum`, `layout.enum.spare`, `layout.enum.absent`, `mach.value.size`, `types.enum`, `syntax.attr`, `mod.spec.fields`

## Question

Is [RFC 0212](../design/rfcs/0212-spare-values.md) accepted? `Option<NonZero<u32>>` takes 8 bytes and would take 4. An
enum stores no tag where one of its variants has values to spare, tags shrink to a byte, and as a second step fields are
placed in the order that takes least space. A type can declare its spare values, and the compiler proves them.

**Recommendation:** accept it. The rule is Rust's, compared with rustc on random types. The price is that proofs which
name the size of an enum or a struct change, and that a later change to the rule may break such proofs again.

## Log

### 2026-12-30, project thread

The owner asked for Rust's optimization, was "okay with us relying on proofs", and was "not happy with restrictions that
don't exist in rust like only variant holding data". Then asked for this RFC, with small tags and with the order of
fields as step two, and for an implementation plan.

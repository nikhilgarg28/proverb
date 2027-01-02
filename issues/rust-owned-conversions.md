# How can a Rust container transfer ownership to Proverb?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting [RFC 0252](../design/rfcs/0252-rust-ownership.md) and building the conversions
- **Rules:** `rust.owned`, `rust.owned.parts`, `rust.owned.capacity`, `rust.owned.allocator`, `rust.owned.target`, `rust.owned.map`

## Question

How should the library prove that the block Rust hands back may be owned
and eventually freed by Proverb? The following options keep conversion
explicit and leave the two kinds of map independent.

1. **Recommended, subject to the evidence below.** Give the two container
   pairs implementations of the common trait and a narrow, audited way to
   transfer a whole owner. Keep the bound on allocated bytes in the vector.
   Then the public operation is total on supported builds.

   ```rust
   let r = RustVec::from(v);
   let v = Vec::<u32, Malloc>::from(r);
   ```

2. Keep the larger range of capacities on the Proverb side and check the
   byte limit on the way out. Failure gives the untouched vector back.
   This still needs a trusted transfer and loses the unconditional spare
   capacity word for Proverb's vector.

   ```rust
   let r = RustVec::try_from(v)?;
   ```

3. Keep separate allocations and move the elements. This needs no new
   allocator assumption but takes linear time and can fail to allocate.

   ```rust
   let r = RustVec::from_iter(v.into_iter());
   ```

For the first two, require a proof that Rust's allocator really accepts
these blocks on the selected target and pinned toolchain. Reject a build
that selects its own allocator. If compatibility cannot be established,
keep that target disabled. For option 1, require a checked derivation of
the byte bound through every constructor and growth path, including a
separate stored capacity for zero-sized elements. If changing the limit on
successful reservations is unacceptable, choose option 2.

All three preserve [the restrictions on values Rust may lose](../design/decisions/rust-results-must-be-discardable.md)
and [the byte conversion checks](../design/decisions/transmute-needs-a-derive.md).
The first two would conflict with `rustout.copy-allocation` if applied
to printed Rust. Keep that backend out of this proposal. None authorizes
a general exception to `env.birth`.

## Log

### 2027-01-02

Opened for the draft. The name and signature of the common trait depend on
the representation design. The draft neither accepts that design nor
changes the current byte conversions.

The trial for this draft moved an existing owner through four checked
bodies. Without the bodies P0290 rejected all four. Neither result
justifies minting an owner for a pointer obtained from Rust. The review
needs to identify a consuming operation for the incoming Rust value
that establishes the right to the current block, even after growth.

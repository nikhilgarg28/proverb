# Saved work on Rust interop, 2027-01-02

Not for review or merging. It holds trials that no pull request has.

- `for-loop/`: the trial for RFC 0250, `for` over items that have a destructor. `std.patch` applies to `std/` at ce0b3727f0. One error is
  left: the `where` line that `fix.py` adds to `Iter::rfind` in `std/iter/api.prvb` doesn't belong there. `app/` has the unfinished test that
  leaving a loop early drops the rest exactly once.
- `layout-compare/`: compares the kernel's layout terms with the rule on random types (RFC 0212, milestone 4).
- `global-allocator/`: a Rust crate with its own `#[global_allocator]`, which works today since strings are copied.
- `shared-code-speed/`: the programs behind the timings in `issues/spare-values-build.md`.

## State

- Milestone 4 of RFC 0212, the order of fields, is on `claude/order-of-fields`, which has no pull request yet. Joined with main at b0113a652a,
  but no tests have run on the joined version. Before joining, the two erasers agreed on all 1,158 programs, and the exported programs of
  `litmus-chapter13` are unchanged by the join. Next: the build, `cargo test --workspace`, `xtask check`, `pr-check`, then the pull request.
- Then: try `Vec` and `Box` to Rust's as implementations of the one trait `Transmute`, with `Vec`'s bound on its capacity, and write RFC 0252
  with the three conditions on allocators and the explicit conversion of hash maps.
- Then build RFC 0249, and write RFCs 0250 and 0251.

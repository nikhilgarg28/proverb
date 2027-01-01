# RFC 0248: Print a checked package as readable Rust

- **Status:** draft
- **Issue:** issues/readable-rust-output.md
- **Supersedes:** none

## Summary

`src/lib.prvb`

```proverb
/// The caller proves the bound.
pub fn at(bytes: &[u8], i: usize) -> u8 needs(@(i < bytes.len())) {
    bytes[i]
}

pub fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // The bound holds here.
    Some(at(bytes, i))
}
```

`src/lib.rs`

```rust
#![no_std]

/// The caller proves the bound.
/// Needs `i < bytes.len()`.
pub(crate) fn at(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}

pub fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // The bound holds here.
    Some(at(bytes, i))
}
```

## Motivation

A Rust caller can pass `usize::MAX` to `byte` and get `None`. It cannot call `at`.
Conversely, hiding everything with a `needs` block would hide the constructor
of LevelDB's block builder merely because it allocates.

## Design

[Proposed chapter 248](../../spec/248-proposed-rust-output.md) gives the rules.
**Four decisions by Nikhil on 2027-01-01** constrain this draft.

1. [Visibility](../decisions/rust-exports-take-foreign-roots.md). Keep proof-taking functions `pub(crate)`. Roots C can supply, including `&Heap` and `&Abort`, allow public calls.
2. [Packages](../decisions/proverb-dependencies-are-rust-modules.md). Print Proverb dependencies as modules of one crate.
3. [Panic](../decisions/rust-output-guards-calls-into-rust.md). Only crates calling Rust crates or caller closures or traits check the strategy. Refuse normal unwind builds there. Allow tests with plain `cargo test`.
4. [Translation](../decisions/rust-printer-refuses-unknown-operations.md). Refuse unknown operations and compare Rust execution with C in the repository. Full correspondence can come later.

**Everything else is open**, including how to meet decision 3, and whether
`Box<BlockBuilder>` may escape despite `!Discard`. The proposed command is
`proverb build pkg --emit rust -o dir`. Use the typed tree with the operations
resolved during elaboration, source comments and original signatures.

**Open blocker.** With no dependency or callback the spike printed
`std::ops::assert` as `assert!`. C aborted. An unwinding Rust caller saw
a half-finished write. A test feature also admitted ordinary unwind builds.
[The issue](../../issues/readable-rust-output.md) asks Nikhil about these
limits. Neither trial changes decision 3.

### Open mapping of Proverb's library

| Proverb | Rust | When | Difference to check |
|---|---|---|---|
| Numbers, `bool`, `char` | Same types in core | Same target width and validity | Exact bits, wrapping versus proved arithmetic |
| References, slices, `str` | `&T`, `&mut T`, `&[T]`, `&str` | Same loan and lifetime | Preserve reborrows, deref and copied foreign arguments |
| `Option`, `Result`, tuples | Core equivalents | Same observable layout and identity, or explicit boundary conversion | A generic Rust argument can distinguish two nominal types |
| `Vec<T, A>` | `alloc::vec::Vec<T>` or adapter | Same allocator and capacity contract | Failed push returns the element. Reserve fallibly first |
| `Box<T, A>` | `alloc::boxed::Box<T>` or adapter | Same ownership, allocation and release | Plain construction cannot implement recoverable failure |
| `String` | Alloc string or distinct wrapper | Same encoding and observable operations | Preserve failure and Proverb versus Rust identity |
| `Ptr<T>`, `Foreign<T>` | Private raw or opaque handle | Reviewed binding | Provenance, ownership and thread restrictions |
| Cells, atomics, locks | Reviewed support where available | Same layout, access and ordering | Dynamic borrow panics, poisoning and weaker fences are observable |

Prefer a small audited map with generated bodies or support for differences.
Reject uncovered cases. Do not assume that `Malloc` equals Rust's global
allocator, that a custom allocator API is stable, or that capacity growth
matches. Use fallible reservation and return the original element on error.
Check even `or_abort` for the process-wide abort rule. The [experiments](https://github.com/nikhilgarg28/proverb/pull/1331)
found a recoverable allocation converted to abort, and a wrong float conversion
that compiled cleanly.

## Rules

| Rule | Examples |
|---|---|
| `rustout.command` | `litmus-packages/rust-output/destination-empty.accept.json`, `litmus-packages/rust-output/destination-occupied.reject.json` |
| `rustout.operation` | `litmus-packages/rust-output/float-ok.accept.json`, `litmus-packages/rust-output/float-bad.reject.json` |
| `rustout.modules` | `litmus-packages/rust-output/identity-ok.accept.json`, `litmus-packages/rust-output/identity-bad.reject.json` |
| `rustout.public` | `litmus-packages/rust-output/rights-ok.accept.json`, `litmus-packages/rust-output/rights-bad.reject.json` |
| `rustout.forget` | `litmus-packages/rust-output/ticket-ok.accept.json`, `litmus-packages/rust-output/ticket-bad.reject.json` |
| `rustout.crates` | `litmus-packages/rust-output/features-ok.accept.json`, `litmus-packages/rust-output/features-bad.reject.json` |
| `rustout.library` | `litmus-packages/rust-output/ceiling-ok.accept.json`, `litmus-packages/rust-output/ceiling-bad.reject.json` |
| `rustout.native` | `litmus-packages/rust-output/prototype-ok.accept.json`, `litmus-packages/rust-output/prototype-bad.reject.json` |
| `rustout.panic` | `litmus-packages/rust-output/consumer-ok.accept.json`, `litmus-packages/rust-output/consumer-bad.reject.json` |
| `rustout.tests` | `litmus-packages/rust-output/selection-ok.accept.json`, `litmus-packages/rust-output/selection-bad.reject.json` |

## Interactions

* Apply RFCs 0227 and 0229 for references, 0243 for constants, and
  0228 as amended by 0232 and 0234 for Rust calls. Keep the selected impl
  as blanket implementations arrive. The spike used the older place modes,
  two direct Rust functions and hand-written foreign adapters. On its base,
  `bytes` names a place so the example passes `&bytes`. Under 0227 `bytes`
  is the reference. The spike has no general const or blanket impl support.
* **Depends on pending RFC 0249** for package authorization. The authorized
  option selects std for that package and `use rust::std::thread` prints
  as `use std::thread` without a Cargo dependency for std. Native and C
  links follow 0249. With neither an opt-in nor a Rust crate anywhere in
  the program, they link no Rust runtime.
* Packaging printed C and C libraries belongs to RFC 0253.
* On acceptance extend [TRUST.md](../TRUST.md) for the typed printer,
  export analysis, mappings, panic policy and final Rust toolchain.
  No new proof axiom or change to the core model is proposed.

## Alternatives

Share source coordinates, name selection, foreign checks and provider
metadata with C. Keep Rust borrowing and operations language-specific.
IR alone loses names, lifetimes and generic structure. Matching every
operation through erasure costs compiler work and compile time. A public
`unsafe fn` shifts proof duties to Rust callers. A separate test workspace
costs process launches and loses ordinary in-file test discovery.

## Prior art

[Cargo's resolver](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2)
can unify dev features in mixed builds. [Rust permits forgetting values](https://doc.rust-lang.org/std/mem/fn.forget.html).

## Unresolved questions

[The decision issue](../../issues/readable-rust-output.md) lists the open
choices, costs and blockers. First verify the panic and ownership boundary,
then build printing, then packaging. In the paper examples, text files
specify requests or inventories and Rust
files represent clients or candidate output to judge, as the question says.
The spike is evidence for particular programs only.

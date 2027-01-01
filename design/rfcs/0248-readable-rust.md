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

pub extern fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // The bound holds here.
    Some(at(bytes, i))
}
```

`src/lib.rs` in the implementation crate, with the C adapter in a separate module

```rust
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

A Rust caller gets `None` for `byte(b"", usize::MAX)`. It cannot call
`at`. Removing `extern` from `byte` would make it a Proverb-only API too.
The C adapter must convert the slice and optional result under RFC 0115.

## Design

[Proposed chapter](../../spec/248-proposed-rust-output.md) · [open choices and counterexamples](../../issues/readable-rust-output.md).
Proposed command `proverb build pkg --emit rust -o dir`.

Nikhil decided four points on January 1. Their later direction informs
the draft. All refinements remain open.

| Decided at 20:18Z | Direction at 20:45Z and open details |
|---|---|
| [Proofs stay private. Rights C supplies permit publication.](../decisions/rust-exports-take-foreign-roots.md) | Require external intent. Rust lends `&Rust` or a shared subset. Keeping owned roots C-only would narrow the decision. The `!Discard` exception is open. |
| [Proverb dependencies are modules.](../decisions/proverb-dependencies-are-rust-modules.md) | Emit each package once per invocation. Thin crates re-export the checked interfaces. Sharing across invocations remains open. |
| [Guard normal builds only for calls into Rust crates or caller closures or traits. Keep plain `cargo test`.](../decisions/rust-output-guards-calls-into-rust.md) | Add `testing::strict();` to each test. Report expectation failures via `Result`. Isolation, mixed builds and the pure abort counterexample remain open. |
| [Refuse unknown operations and compare with C. Full correspondence can wait.](../decisions/rust-printer-refuses-unknown-operations.md) | Match resolved operations on the typed tree. Regenerate shared-language files byte for byte and compare execution too. |

[Two libraries](https://github.com/nikhilgarg28/proverb/blob/d60883425df6516e725ba0c1d4a7c2f9cd41aad8/spikes/rust-output/DIRECTION.md)
exchanged one `Token`. Separate copies failed with E0308.
[All 25 modules](https://github.com/nikhilgarg28/proverb/blob/d60883425df6516e725ba0c1d4a7c2f9cd41aad8/spikes/rust-output/SELF.md)
printed identically and agreed with C on 175 evaluations.

Keep the C symbol in the C-facing artifact. Under the **open** extension
to `trust.abi.export`, `pub extern "Rust" fn len(&self) -> usize` would
become a Rust `pub fn len(&self) -> usize` with no C symbol. Both Rust
interfaces need an exception to the C-only rule in `trust.abi.foreign`.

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
| `rustout.self` | `litmus-packages/rust-output/identical-ok.accept.json`, `litmus-packages/rust-output/identical-bad.reject.json` |
| `rustout.public` | `litmus-packages/rust-output/rights-ok.accept.json`, `litmus-packages/rust-output/rights-bad.reject.json` |
| `rustout.rights` | `litmus-packages/rust-output/loan-ok.accept.json`, `litmus-packages/rust-output/loan-bad.reject.json` |
| `rustout.rustabi` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `rustout.forget` | `litmus-packages/rust-output/ticket-ok.accept.json`, `litmus-packages/rust-output/ticket-bad.reject.json` |
| `rustout.crates` | `litmus-packages/rust-output/features-ok.accept.json`, `litmus-packages/rust-output/features-bad.reject.json` |
| `rustout.library` | `litmus-packages/rust-output/ceiling-ok.accept.json`, `litmus-packages/rust-output/ceiling-bad.reject.json` |
| `rustout.native` | `litmus-packages/rust-output/prototype-ok.accept.json`, `litmus-packages/rust-output/prototype-bad.reject.json` |
| `rustout.panic` | `litmus-packages/rust-output/consumer-ok.accept.json`, `litmus-packages/rust-output/consumer-bad.reject.json` |
| `rustout.tests` | `litmus-packages/rust-output/selection-ok.accept.json`, `litmus-packages/rust-output/selection-bad.reject.json` |
| `rustout.hook` | `litmus-packages/rust-output/same-file-ok.accept.json`, `litmus-packages/rust-output/same-file-bad.reject.json` |

## Interactions

* Apply RFCs 0227 and 0229 for references, 0243 for constants, and
  0228 as amended by 0232 and 0234 for Rust calls. Keep the selected impl
  as blanket implementations arrive. The spike uses two direct Rust functions
  and hand-written foreign adapters. Its source still uses `at(&bytes, i)`.
  Simple `*x` and `&mut` examples already round-trip. The spike has no general const or blanket impl support.
* **Depends on pending RFC 0249** for package authorization. The authorized
  option selects std for that package and `use rust::std::thread` prints
  as `use std::thread` without a Cargo dependency for std. Native and C
  links follow 0249. With neither an opt-in nor a Rust crate anywhere in
  the program, they link no Rust runtime.
* Packaging printed C and C libraries belongs to RFC 0253.
* On acceptance extend [TRUST.md](../TRUST.md) for the typed printer,
  export analysis, mappings, panic policy and final Rust toolchain.
  No new proof axiom or change to the core model is proposed.

A later `using` scope could select a different panic policy. It would
need to say which calls may unwind, which obligations survive each exit
and how that choice interacts with a program-wide strategy and test hook.
This proposal defines no such scope.

## Alternatives

Share source coordinates, name selection, foreign checks and provider
metadata with C. Keep Rust borrowing and operations language-specific.
IR alone loses names, lifetimes and generic structure. Matching every
operation through erasure costs compiler work and compile time. A public
`unsafe fn` shifts proof duties to Rust callers. A separate test workspace
costs process launches and loses ordinary in-file test discovery.

## Prior art

[Cargo's resolver](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2)
can unify dev features in mixed builds. [Hooks run before unwinding](https://doc.rust-lang.org/std/panic/fn.set_hook.html),
but [resuming an unwind bypasses them](https://doc.rust-lang.org/std/panic/fn.resume_unwind.html).
[Rust permits forgetting values](https://doc.rust-lang.org/std/mem/fn.forget.html).

## Unresolved questions

[The decision issue](../../issues/readable-rust-output.md) lists the open
choices, costs and blockers. First verify the panic and ownership boundary,
then build printing, then packaging. In the paper examples, text files
specify requests or inventories and Rust
files represent clients or candidate output to judge, as the question says.
The spike is evidence for particular programs only.

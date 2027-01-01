# Can two libraries share a type? Can a test catch a half-finished write?

Follow-up to [the Cargo trials](FOLLOWUP.md) on the same Mac with Rust
1.101.0. [The byte-for-byte corpus](SELF.md) has separate results.

## The external entry

The original [proof example](tests/proof/src/lib.prvb) now has an explicit
`pub extern fn lookup`. Its [Rust projection](samples/proof/src/lib.rs)
returns a byte as a number or 999, including for an empty slice and the
largest index. Both ordinary `pub fn byte` and proof-taking `pub fn at`
became `pub(crate)`. The [Rust example](samples/proof/examples/index.rs)
ran in both profiles. Substituting either private call failed with E0603.
[The C trial](boundary.py) still returned 42 or 999 through `pick` and
rejected making `at` external with P0221. The new `lookup` is also an
external entry. This printer exercises the visibility change only. It
still has fixture-specific rights checks and does not generate C adapters
or implement the proposed `extern "Rust"` syntax.

## One implementation and two re-exports

[shared.py](shared.py) checked the four [Proverb packages](shared) and
built the joined program with `--backend c --profile release`. It exited
42. The first print got P0105 because the spike discarded `public = true`
when reloading dependencies. The printer now passes that fact through.

A single print follows the two paths to `common`. The output contains
one `common/lib.rs` with `pub struct Token` and `pub(crate) fn checked`.
The [parser](shared/parser/src/lib.prvb) proves the range before it calls
`checked`. The [reader](shared/reader/src/lib.prvb) receives that very type.

Python replaces the synthetic selection program's `main.rs` with this
`lib.rs`, writes manifests, facades and the client, and runs rustfmt.
The three module bodies come from the typed printer.

```rust
#[path = "common/lib.rs"]
mod common;
pub use common::Token;
#[path = "parser/lib.rs"]
pub mod parser;
#[path = "reader/lib.rs"]
pub mod reader;
```

```rust
// parser/src/lib.rs
pub use generated::parser::*;
pub use generated::Token;
```

The reader facade has the same lines with `reader`. Each exposed module
in this trial contains only one public function. A general printer must
check every re-export and the implementation crate's own public surface.

```rust
let parsed: parser::Token = parser::parse(42);
let shared: reader::Token = parsed;
assert_eq!(reader::read_token(shared), 42);
assert_eq!(reader::read_token(parser::parse(256)), 0);
```

With warnings denied the dev and release clients printed `42 0`. Trying
`parser::checked(256)` failed with E0425. As a control, making two
independent Cargo packages with identical copies of the implementation
failed with E0308 at the assignment. Restoring one dependency passed.
This tests the crate identity difference without invoking the printer
twice. No unsafe Rust in the generated implementation. No publication to
a registry or test of version skew across actual releases.

Separate publication can work if both facades still depend on one resolved
implementation identity. Independent generation needs an explicit shared
dependency whose entire incoming surface works for ordinary Rust clients.
Any call that still needs Proverb evidence must stay in one implementation.
A type alias, equal version numbers or equal bytes cannot merge distinct
nominal types, global storage or implementations.

## Hooks

I was wrong about timing in [the first report](RUST.md). A [panic hook](https://doc.rust-lang.org/std/panic/fn.set_hook.html)
runs **before** unwinding, including inside a catch and on other threads.
The hook is global. [`resume_unwind`](https://doc.rust-lang.org/std/panic/fn.resume_unwind.html)
deliberately bypasses it.

[hooks.py](hooks.py) uses the coordinator's [trial](hook) with additional
cases. Each case ran via local qcargo in a fresh invocation with warnings
denied, then again in release. For example, `test --offline --lib --
tests::caught --include-ignored --exact --nocapture`. Each column agreed
in dev and release. “Caught” means a catch observed `x=0` during a
write that should restore 1.

| Case | Exempt the test file | Abort on every hook invocation |
|---|---|---|
| Ordinary successful call | Pass | Pass |
| Failing test `assert_eq!` | One failed test | SIGABRT |
| Dependency panic directly, on a worker, inside its own catch | SIGABRT in all three | SIGABRT in all three |
| Production function in the same file | Caught | SIGABRT |
| Dependency `#[track_caller]` function reporting the calling file | Caught | SIGABRT |
| `resume_unwind` after writing 0 | Caught | Caught |
| Replace hook, then panic | Caught | Caught |
| Consumer integration test with no hook | Caught | Caught |
| Test returns `Err` | One failed test | One failed test |

I also ran pairs in order with one test thread. After a same-file panic
the strict process never ran the second test. After `Err` it did.
The strict variant in the script replaces only the hook helper. The
recommendation for generated tests is one line (`testing::strict();`),
and ordinary test-result reporting for expected failures. No exemption
by file or message. A genuine abort must still end the process. This
reduces exposure and **cannot guarantee** no unwind. The child-per-case
and guarded-payload experiments remain relevant for isolation. The hook
does not solve the Cargo feature problem or control downstream tests.

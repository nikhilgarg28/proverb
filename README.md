# Proverb

Proverb is a small systems language with proofs. This repository holds its
specification, the design record behind it, and a corpus of small programs
that the specification must accept or reject.

The compiler parses, resolves and type checks source, and compiles the
modelled core fragment to C11 or, through Cranelift or LLVM, to objects for
Linux (x86-64 and 64-bit ARM) and macOS (Apple silicon). The source elaborator and backend support a limited fragment;
the programs in `examples/` and `litmus/` are written against the
specification. The Lean model in `lean/` checks and runs core programs;
native executions are compared with it. The plan for the compiler is in
[design/compiler.md](design/compiler.md), and what its errors must look
like in [design/diagnostics.md](design/diagnostics.md).

[Tour](https://nikhilgarg.net/proverb/tour/) · [Language reference](https://nikhilgarg.net/proverb/reference/) · [Performance](https://nikhilgarg.net/proverb/performance/)

## What Proverb is

- No garbage collector, no `async`, no `unsafe`.
- Compiles to C, with explicit extern interfaces for the C ABI, and imports C headers.
- Proofs are ordinary values, checked by a small kernel on Lean's type theory.
- Permissions are values too. Ownership of memory, and any other resource a
  library wants to define, is expressed with them and verified.
- Fast to compile: a module depends only on the signatures of what it imports.

Two rules shape the design:

1. **The language may know traits, never library types.** Syntax such as
   `v[i]`, `*r` and `?` is bound to a trait. `Vec`, `Box`, `Option` and
   the lifetime library are ordinary library code.
2. **Nothing a function needs is missing from its signature.** A function's
   `needs` and `gives` blocks list every proof and permission that flows in
   or out.

## Layout

| Path | Contents |
|---|---|
| `spec/` | The specification, as rules with identifiers; chapters 13 and 14 define the core and the elaboration into it |
| `design/` | Design records, the compiler plan, the diagnostics standard and the trust model |
| `design/rfcs/` | Numbered proposals, decisions and their rule/example traceability |
| `litmus/` | Small programs that must be accepted or rejected, one question each |
| `litmus-packages/` | Declarative multi-package design cases; not yet an executable test suite |
| [examples/](examples/README.md) | Working programs, proofs, client tests, benchmarks and design studies |
| [packages/](packages/README.md) | Packages kept and tested with the compiler, such as `mimalloc` and `jemalloc` |
| `issues/` | Open decisions, design work, tasks and soundness questions |
| `diagnostics/` | One page per error code |
| `lean/` | The Lean model of the core |
| `compiler/` | The compiler and the repository's checks |
| [jitter/](jitter/README.md) | Standalone demand-driven native execution engine and shared artifact store |
| [website/](website/README.md) | Static website generator, local preview and publishing instructions |

Anyone changing the repository starts with [AGENTS.md](AGENTS.md).

Start with `spec/README.md` for conventions, then `spec/01-overview.md`.

From `compiler/`, `cargo run -p proverb-driver -- erase <core.json>` prints
the runtime IR, `emit-c <core.json>` prints its C11 translation
unit, and `emit-header <core.json>` prints the approved public C interface.
All check the input first and accept raw programs or exported fixtures.
Only `pub extern` definitions publish foreign names; type qualification is
validated before erasure. These library outputs have no host launcher. See
`compiler/crates/backend_c/README.md` for bindings and representation.
`cargo xtask diff-run` compares chapter 13 erasure and C, Cranelift and LLVM O0/O3 execution of the `litmus-chapter13` mains with Lean's run
(requires `cd lean && lake build core-run` and a C compiler with sanitizers; LLVM 23 or 19 is also required; native memory operations are not sanitizer-instrumented).
`cargo xtask diff-run --fuzz 200` does the same for 200 random chapter 13 programs from the Lean generator (`lean/Proverb/CoreSpec/Fuzz.lean`; requires `lake build export core-run`).
`cargo xtask bench-backends --record` measures erasure, shared verification,
all three code generators, external C compilation and linking. See
`compiler/crates/backend_cranelift/README.md` for the native prototype’s scope.

## Building a program

From `compiler/`, build the CLI with `cargo build -p proverb-driver`; the
binary is `target/debug/proverb`. `cargo xtask tuned-build` makes a release
binary that takes about 10% less time to compile a program than an ordinary
one, `target/tuned/release/proverb`. Building it takes two to three times as
long. `cargo xtask rust-bridge` lets the binaries built here use Rust crates (it needs
`rustup component add rustc-dev llvm-tools`). For the currently supported source fragment:

```sh
proverb check path/to/package
proverb build path/to/package --timings
proverb run path/to/package --profile release
proverb build path/to/package --backend c --emit c -o library.c
proverb build path/to/package --emit header -o library.h
```

On Linux (x86-64 and 64-bit ARM) and macOS (Apple silicon), development builds
default to Cranelift and release builds to LLVM at O3. Elsewhere both use C. `--backend c|cranelift|llvm` selects explicitly. `build` emits an executable by
default; `--emit obj|c|header|clif|llvm-ir` emits a library artifact without a launcher.
Source paths default to `.` without searching parent directories.
`b`, `c` and `r` are aliases for `build`, `check` and `run`.
`--core file.json` requires an explicit file and accepts core input instead of
source, checking it before use. The initial entry is an ordinary root `main()`
returning unit or `u32` with no caller
obligations. Unit exits successfully; POSIX observes the low eight bits of
a `u32` status. Unsupported source features still receive diagnostics.

`--timings-json report.json` records compiler stages, including external C
compilation and linking, separately from program execution. See the
[CLI guide](compiler/crates/driver/README.md) for artifacts, profiles, failure
handling and current limits. `typecheck` retains the name/type-only check.

### Pinned Linux C builds

Place `Proverb.toolchain.toml` beside your workspace manifest or standalone
package manifest. Name your records under `toolchains` and select one with
`proverb build --frozen --toolchain release`:

```toml
version = 1

[toolchains.release]
target = "linux/amd64"
backend = "c"
compiler-sha256 = "sha256:<SHA-256 of the proverb executable>"
image = "docker.io/library/gcc@sha256:<Linux amd64 image digest>"
```

Prepare the image locally with `docker pull --platform linux/amd64 IMAGE`.
The selected record uses the built-in standard library and runs the image's
`/usr/local/bin/gcc` with no network and a fixed `SOURCE_DATE_EPOCH`. Only
the C build's intermediate files are mounted. `Proverb.lock` still owns
package source selection. See
[`reproduce_linux_c.py`](.github/scripts/reproduce_linux_c.py) for an
executable two-checkout example.

## Name

A proverb is a short saying that is true. A checked contract is the same
thing. The word also has "prove" inside it.

Source files end in `.prvb`. Packages and handles use `proverb-lang`.

The LLVM backend needs the shared library of LLVM 23 or 19 (`libllvm19` on
Debian/Ubuntu, `llvm@23` in Homebrew; a Rust toolchain ships LLVM 23).
See [its README](compiler/crates/backend_llvm/README.md) for installation,
optimization policy, ABI support and limitations.

## License

Proverb is available under the [MIT License](LICENSE).

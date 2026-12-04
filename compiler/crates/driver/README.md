# Proverb command

`build`, `check` and `run` accept source paths, defaulting to the current
directory (`.`) when none are supplied. A single directory input searches its
ancestors for the nearest `Proverb.toml`. `--manifest-path` selects an exact
manifest. A file input continues to use loose-source mode.
Their aliases are `b`, `c` and `r`, with the same options and defaults.
In loose-source mode, a directory is a package and a file is a package of one
file. The first package supplies the executable entry. Source flows through parsing, resolution,
typing, elaboration, core checking, erasure and runtime IR verification. Unsupported
source constructs fail with their existing diagnostic; this CLI does not
extend the elaborator's fragment. `--core` instead reads one raw core JSON
program or exported fixture and checks it independently of the fixture label.
It requires an explicit JSON file path; the directory default applies only to
source compilation.

```sh
proverb check
proverb build
proverb run
proverb check app/ --executable
proverb build app/ --profile dev --backend cranelift -o target/app
proverb run app/ --profile release
proverb build app/ --emit obj -o library.o
proverb build app/ --emit header -o library.h
proverb build app/ --emit c -o library.c
proverb build app/ --emit clif -o library.clif
proverb build --core program.json --timings --timings-json target/timings.json
```

`check` verifies a library without requiring an entry or runtime binding
implementations; `--executable` additionally validates the original `main`
signature. `--types` prints local types. `typecheck` retains the earlier
name/type-only command. The developer commands `parse`, `resolve`, `elab`,
`erase`, `emit-c`, `emit-header` and `explain` remain available.

## Artifacts and profiles

`build` defaults to `--emit exe`. Other artifacts (`obj`, `c`, `header`,
`clif`, `llvm-ir`) are libraries and do not include a host launcher. Library artifacts
need no `main`. Object files are PIC; use the system linker to make shared
libraries. Headers use the same extern admission/publication policy for all
backends. Only approved pub extern definitions have public foreign names.
Ordinary function layouts and calling conventions remain internal details.

`--profile dev` defaults to Cranelift on Linux x86-64 and C elsewhere.
`--profile release` defaults to LLVM on Linux x86-64 and C elsewhere. Explicit `--backend c|cranelift|llvm` overrides
that choice. C uses `-O0`/`-O2`; Cranelift uses no optimization/speed
optimization. LLVM uses O0/O3. All preserve overflow checks, assertions and explicit aborts.
`--emit c` implies C, `--emit clif` implies Cranelift, and `--emit llvm-ir`
implies LLVM; conflicting explicit
backends are errors. Native objects use the host ISA, without source debug or
unwind information. There is no target selection or incremental cache yet.

The default path is `target/<profile>/<first-input-name>` with `.o`, `.c`,
`.h`, `.clif` or `.ll` for non-executable artifacts. `-o` overrides it. `run` always
builds an executable at the default path and forwards its status. Program
arguments and build manifests are not supported. On Unix, a signal is
reported as `128 + signal`; ordinary nonzero program statuses are not compiler
errors. Build failures return 1, usage errors 2. A `u32` entry supplies its low
eight bits as POSIX status; a unit entry returns success.

## Tools, errors and timing

`CC` names a compiler/linker-driver executable, default `cc`; it is not a
shell command. C builds invoke compilation and linking separately. Cranelift and LLVM
emit objects in process and uses CC only for final linking. C text, headers,
Cranelift/LLVM IR and native object emission need no external compiler.
LLVM emission requires `libLLVM-19.so` (`libllvm19` on Debian/Ubuntu), or an
absolute path supplied with `PROVERB_LLVM_LIBRARY`. It is loaded only when
that backend is selected; no silent fallback changes the requested backend. `check`
uses neither compiler nor linker. This prototype supplies only the five
model memory primitives, not arbitrary trusted FFI imports or test bindings.

Inputs cannot be artifact/report destinations. A successful build atomically
replaces the output on its filesystem; a failed compile/link leaves the old
artifact intact and retains intermediates at a printed directory. Concurrent
builds use distinct temporary directories. `--json` writes one diagnostic
object per line to stdout; progress and timings use stderr. Source bounds proof
failures are reported as P0312. Other core rejections of elaborated source
are reported as compiler bugs with saved core when possible.
P0902 explains entry admission; P0903 explains file/tool failures.

`--timings` prints stage wall times. `--timings-json <path>` saves schema 1
with command, backend, profile, artifact kind/path, requested worker count,
host, compiler version, success, total milliseconds and named stage samples.
It reports failed stages as well as successful ones. Times include reading,
parsing, resolution, typing, elaboration, core check/declaration preparation,
erasure, backend preparation, C text/native code generation, native object
assembly, artifact writes, C compilation and linking as applicable. Native
C compilation is explicitly zero. LLVM reports `codegen-llvm`, `llvm-verify`,
`llvm-optimize` and `llvm-object`; release uses O3 without LTO or fast math. Samples do not overlap; total also includes
setup, diagnostics and small gaps. Source programs with arithmetic scope
metadata additionally report `source-proof-scopes`: core admission with source
fact visibility enforced before erasure or specialization. Backend admission
still rechecks the transformed program. Timing-report serialization and program
execution are excluded. `--threads N` selects workers, with 0 meaning all
available cores. C compiler and linker processes use their default workers.
For reproducible synthetic measurements with tool versions and repeated
samples, use `cargo xtask bench-backends --record`.


The directory/file commands above remain loose-source compatibility inputs.
They do not implement N16's normal manifest-backed package build. That
entry awaits the exact package-formats decision in package-management PR
#36; the frontend's `PackageSource::read_named` API already accepts explicit
names and rejects invalid naming metadata independently of physical paths.

## Selected target assumptions

`--pointer-width 32|64` and `--endian little|big` select source-checking
assumptions (defaults: host). These options also apply to `typecheck` and
`elab`. Size literals and generated library declarations use that target;
size types become concrete integers during elaboration. `--core` rejects
retargeting options because the serialized artifact already records its
assumptions. C and public headers assert the selected width/byte order at
C compilation; both native backends currently require the host assumptions.

This is not a cross-toolchain installer or a new Rust backend. `--emit c`
can produce source for a different supported target, but compiling it needs
a matching C toolchain. Artifacts carry the assumptions; no persistent
proof/build cache is implemented. Any future cache must key them too.


## RFC 0006 implementation progress

Manifest builds support conventional or declared library and binary roots,
explicit inline and file module declarations, path attributes, descendant
module visibility with ancestor restrictions, exact cfg inputs, and cfg selection
before name and proof checking. Imports support nested use trees, aliases,
dependency anchors, globs and re-exports at module and block scope. Trait
method lookup uses the traits available in the calling scope. Short qualified
calls such as `Trait::method(&value)` use explicit argument modes and infer
the implementing type from the receiver. Type arguments for generic traits
are written on the qualifier. Use `--lib` or `--bin NAME` when a package has
several targets.
Selected workspace members can inherit package metadata and same-key
dependency definitions. Inherited dependency paths are workspace-relative.
Active local path dependencies use direct aliases. Private development
dependencies are selected for test crates only. Matching platform entries
compose for one selected local instance. Disagreeing exact cfg selections fail.
Manifest feature groups can be selected with repeated `--features` flags and
`--no-default-features`, including through `proverb test`. Active local dependency
requests combine before cfg selection, including requests from different aliases
or transitive dependents. Default opt-out applies to the requesting edge. An
implicit own-library edge uses the same feature set as the root.
Local path dependencies may be optional. Feature groups can activate those edges
with `dep:alias` and forward requests with `alias/feature` or `alias?/feature`.
Weak forwarding only adds a request through an active edge of that consumer.
The feature catalogue includes keys from unselected crates. Crate, platform and
development selection still determine which edges the build can activate.
Local resolution validates the declared requirements of all workspace members,
including members enrolled through unselected path dependencies. It retains
off-platform edges and all root feature groups for metadata validation. Outside
the workspace it follows normal library requirements and their requested
features. Only active crates proceed to source and proof checking.
From a workspace root, commands use `default-members`, the root package, or
all members of a virtual workspace. From a member, commands select that
member. Override the package selection with repeatable `-p NAME` or
`--workspace`. A named crate target can limit this selection.

Bare feature flags apply to selected packages declaring the feature.
`--features a/trace` applies to the selected package named `a`. Active
dependency requests combine across all selected packages in one build
context. Production and test contexts compute their unions separately.
Manifest builds produce an object for a selected library unless an explicit
artifact kind is given. `run`, `--output` and `--timings-json` require one
selected package.
Library exposure checks follow public aliases and signature references into
public fields and inherent methods of inferred types. Trait implementation
ownership uses crate identities and normalized ordinary type heads. Exposure
includes foreign traits implemented for reachable local nominal types. Associated
outputs, other client-selectable impls and C layouts require subsequent work.

`proverb test` checks production targets independently, then checks unit and
integration targets with cfg(test), including when listing or filtering tests.
The runner builds one executable per target and invokes selected tests in
fresh children. A passing test needs a successful outcome and exit. The
runner finishes the selected tests in a failing target. Use `--no-fail-fast` to
continue to later targets. Failed tests display up to 8 KiB each from their
separately spooled stdout and stderr. Output from passing tests stays hidden.

For example:

```sh
proverb test --test public_api
proverb test --lib parsing::empty -- --exact --require-match
proverb test --no-fail-fast -- --test-threads 2 --timeout 10s
```

The runner invokes a checked `std::test::Termination` conversion on each test
result. Unit, custom reports, and `Result<T, E>` with the designated conversions
are supported. The current `TestFailure` carries a numeric error code.
Tests currently need an empty caller interface. Owned text diagnostics,
test assertion helpers, remaining bang forms, remote candidate selection,
Git and lock protocols, and host tasks remain implementation work. Unsupported
manifest behavior is diagnosed. Build progress is reviewed in PR #72.

Manifest commands keep local artifacts in `target/proverb-cache` at the
workspace or standalone package root. They reuse successful file parses,
the frontend result when selected declaration text agrees, test registration
when selected headers agree, and checks of unchanged core bodies when their
checking inputs match. Production and test contexts have separate keys.

On Linux x86-64, development tests compile the target with Cranelift and link
a small C launcher. A changed body can reuse other functions' native code.
A filter change can reuse the same native object. The linker and fresh test
children still run. Use `proverb test --timings` to see phase times and reuse
counts. Source signature, type and elaboration work still rerun when active
declarations change. Core replay tracks the function signatures each check
looked up, including when taking a function's address. It compares layouts,
logical definitions and other non-function declarations as a shared environment.

`abort!()` is available in source builds. It has type `!` and lowers to process
termination in each backend. The compiler also supports `cfg!(...)` in selected
manifest source and the existing logical `unfold!(...)` form.

# Proverb command

`build`, `check` and `run` search for the nearest `Proverb.toml` from the
current directory or the supplied directory. `--manifest-path` selects a
manifest exactly. Their aliases are `b`, `c` and `r`. The developer stages
`resolve`, `typecheck` and `elab` accept the same package and crate selectors.

Passing a `.prvb` file selects a single-file package. A directory selects
the nearest ancestor manifest, starting in that directory. Only files
selected by a crate root and its module declarations enter the build.
`--core` takes an explicit core JSON file or fixture.

```sh
proverb check
proverb build
proverb run
proverb check app/ --executable
proverb build app/ --profile dev --backend cranelift -o target/app
proverb run app/ --profile release
proverb build app/ --emit obj -o library.o
proverb build app/ --emit header -o library.h
proverb build app/ --backend c --emit c -o library-c
proverb build app/ --backend c --emit c -o library.c
proverb build app/ --emit clif -o library.clif
proverb build --core program.json --timings --timings-json target/timings.json
```

`check` verifies a library without requiring an entry or runtime binding
implementations; `--executable` additionally validates the original `main`
signature. With a `main`, a reachable standard library declaration whose
body is still `{ .. }` produces [W0007](../../../diagnostics/W0007.md).
The check can still succeed. A build that needs the body fails. The
warning follows references retained by the executable, including function
pointers. It does not predict which branch will run.
`--types` prints local types. `typecheck` retains the earlier
name/type-only command. The developer commands `parse`, `resolve`, `elab`,
`erase`, `emit-c`, `emit-header` and `explain` remain available.

### Portable Chapter 13 Core

`elab --core main.prvb > program.json` checks the source, fills its proofs
and exports the client declarations. The envelope records the target,
entry, foreign names and layout publications. When it names an installed
library revision, the reader loads that exact prefix for the recorded
target. Re-export from source after a compiler or library change.
An explicit source library is included in the program itself.

`check --core program.json`, `erase`, `emit-c` and `emit-header` verify
the supplied evidence without running proof search. They also accept a
Chapter 13 program relative to the prelude or a Lean fixture. Fixture fills
are applied to the supplied declarations. The expected verdict and error
play no role in admission. For example, changing a rejection fixture's
`accept` field cannot make it pass.

## The daemon

Everything that compiles does so in a daemon, because what makes the next
build fast lives in memory. The first command in a workspace starts it, and
there is no other way to compile, so continuous integration uses the same one.
A command sends its arguments, folder, environment and standard streams, and
ends with the exit code that the daemon answers. `proverb run` hands only the
building over: the command itself goes on as the program, with its terminal.

The outermost folder with a `Proverb.toml` has the daemon, so all members of a
workspace share it. It works for one command at a time; another one waits and
says so. Ctrl-C ends the tests of a command at once, and what it compiles by
then is still finished and kept for the next one. If the daemon crashes, the
command starts another and tries once more.

`check`, `build`, `run` and `test` go on from each other. For each target that
they checked, the daemon keeps what every stage made of it, and the next command
does again only what an edit reaches. A target is one root file with one
selection of features, flags and platform; commands with others keep their own,
and take over the functions that are the same. Eight targets stay beside those
of the last command. A release build uses none of this: it does everything
again, except for the standard library, which is compiled with the compiler.

`run` compiles only the functions that the program reaches, and `test` those
that the chosen tests reach. All other code is still parsed, resolved and
checked, with its proofs. What is left are the few things that the compiler can
check but not lower yet. `test` finds them too: it prints its results, then
lowers the rest of each target without compiling it, and fails if that finds an
error. `run` leaves them to `test`, `check` and `build`.

On Linux and macOS the daemon also checks ahead. When a `.prvb` file or a `Proverb.toml`
is saved beside the sources of the last `check`, `build`, `run` or `test`, it
does what that command did up to the point where others would see it: it runs
no test or program, prints nothing and writes no artifact. The next command
then finds that done, and says what is wrong with the program. The daemon waits
until nothing was saved for 20 ms, so a command that follows a save at once goes
first. One that comes later waits for what has begun, which it would need too.
Saves do not keep an idle daemon. `PROVERB_DAEMON_WATCH=0` turns this off.

```sh
proverb daemon status        # its process, age, memory and current command
proverb daemon stop          # also ends the command that it works for
```

A daemon belongs to one compiler and one set of `PROVERB_*` variables. A
command from another compiler, or with other settings, replaces it. It leaves
after three hours without a command. `PROVERB_DAEMON_IDLE` sets another number
of seconds. With 0 it leaves after each command, as tests and measurements
want it, and the command ends once the daemon is gone. Any other daemon is an
orphan when it ends. In a container, an init such as the one of
`docker run --init` has to reap it.

On Linux and macOS it also leaves after a command that left it with more than half of
the machine's memory, or of what its container may use.
`PROVERB_DAEMON_MEMORY` sets another limit in MB. The next command starts a
new daemon, which holds only what the program has then.

The socket of a daemon, and a log with its last words, are in
`/tmp/proverb-<user id>`.

## Artifacts and profiles

`build` defaults to `--emit exe`. An executable has only the functions that
`main` reaches, and the C exports. Other artifacts (`obj`, `c`, `header`,
`clif`, `llvm-ir`) are libraries and do not include a host launcher. Library artifacts
need no `main`. Object files are PIC; use the system linker to make shared
libraries. Headers use the same extern admission/publication policy for all
backends. Only approved pub extern definitions have public foreign names.
Ordinary function layouts and calling conventions remain internal details.

On Linux (x86-64 and 64-bit ARM) and macOS (Apple silicon), `--profile dev`
defaults to Cranelift and `--profile release` to LLVM. Elsewhere both default
to C. Explicit `--backend c|cranelift|llvm` overrides
that choice. C uses `-O0`/`-O2`; Cranelift uses no optimization/speed
optimization. LLVM uses O0/O3. All preserve overflow checks, assertions and explicit aborts.
Both profiles check every proof where it is used. `release` then checks each
function again with the proofs found for it written in.
`--emit c` implies C, `--emit clif` implies Cranelift, and `--emit llvm-ir`
implies LLVM; conflicting explicit
backends are errors. Native objects have no source debug or unwind information.

An LLVM build runs on every processor that the system runs on (`x86-64`, on ARM
`generic` for Linux and `apple-m1` for macOS) unless `--target-cpu` names a
newer set: `x86-64-v2`, `x86-64-v3`, `x86-64-v4`, or `native` for the features
of the build machine. Cranelift always uses the features of the build machine.
The flag is an error where LLVM generates no code.

The default path is `target/<profile>/<first-input-name>` with `.o`, `-c`,
`.h`, `.clif` or `.ll` for non-executable artifacts. `-o` overrides it.
For `--emit c`, a path ending in `.c` produces one translation unit.
Other paths produce a directory of module sources and headers. Compile all
the `.c` files in that directory with the C backend's compiler flags.
Executable and object builds compile one translation unit. `run` always
builds an executable at the default path and forwards its status. Program
arguments are currently unsupported. On Unix, a signal is
reported as `128 + signal`; ordinary nonzero program statuses are not compiler
errors. Build failures return 1, usage errors 2. A `u32` entry supplies its low
eight bits as POSIX status; a unit entry returns success.

## Tools, errors and timing

`CC` names a compiler/linker-driver executable, default `cc`; it is not a
shell command. C builds invoke compilation and linking separately. Cranelift and LLVM
emit objects in process and uses CC only for final linking. C text, headers,
Cranelift/LLVM IR and native object emission need no external compiler.
LLVM emission requires `libLLVM-23.so` or `libLLVM-19.so` (`libllvm19` on
Debian/Ubuntu), on macOS `llvm@23` or `llvm@19` from Homebrew, or an absolute path supplied with `PROVERB_LLVM_LIBRARY`.
Under cargo on macOS, the library of the Rust toolchain will do. It is loaded only when
that backend is selected; no silent fallback changes the requested backend. `check`
uses neither compiler nor linker. This prototype supplies only the five
model memory primitives, not arbitrary trusted FFI imports or test bindings.

Inputs cannot be artifact/report destinations. File artifacts replace their
previous version atomically. For a C directory, the driver stages the bundle
before moving the previous directory aside and publishing the new one.
A failed compile or link leaves the old artifact intact and retains
intermediates at a printed directory. Concurrent builds use distinct
temporary directories. `--json` writes one diagnostic
object per line to stdout; progress and timings use stderr. Source bounds proof
failures are reported as P0312. Unexpected Core rejections of elaborated source
are reported as compiler bugs.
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
setup, diagnostics and small gaps. The `chapter13-check` stage checks
proofs before erasure or specialization. Backend admission checks the
resulting runtime IR. Timing-report serialization and program
execution are excluded. `--threads N` selects workers, with 0 meaning all
available cores. C compiler and linker processes use their default workers.
For reproducible synthetic measurements with tool versions and repeated
samples, use `cargo xtask bench-backends --record`.

For a slow source check, add `--proof-timings` to a command with
`--timings-json`. For example, run
`proverb check --lib --threads 1 --proof-timings --timings-json times.json`.
To see the slowest function bodies first, run

```sh
jq '.stages[] | select(.stage == "chapter13-check") | .bodies
    | sort_by(-.work_ms) | .[:10][] | {function, file, declaration, work_ms}' times.json
```

Each body lists its `requests` in execution order. `solve` asks for a
proof, `complete` fills a term that can contain several holes, `stated`
recovers a local proposition and `join` computes common facts. A request
reports `found` when applicable. One group of holes shares one elapsed
time. IDs are local to the body and revision. A known source site has
a one-based line and a half-open byte range in the function's file.
A generated hole without a precise site has `source: null`.

Body times include checking the evidence and any second pass. Request
times are part of the body time. Parallel jobs may overlap, and these
observations add overhead. They do not add to the stage totals as separate
stages. A failed body still reports work performed up to rejection.
Declarations checked during elaboration, including standalone logic
definitions, are outside this stage. Without the flag there are no
request timers or per-body reports.
With it a command checks every body, also those whose proofs an earlier
command left with the compiler.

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
a matching C toolchain. Artifact and cache identities include these target assumptions.


## Module migration

Add a manifest and explicit crate root, declare each child with `mod`, and
replace directory-derived paths with `crate`, `self`, `super` or a dependency
alias. An item without a visibility modifier is private to its module and
visible to its descendants. Use `pub(crate)` to share it across unrelated
modules in the crate. Use `pub use` to publish an identity without publishing
its containing module.

The embedded standard crate and the runnable code-organization example use
explicit module roots. Resolver fixtures use an explicit list of files
in `sources.txt` or a single `main.prvb`. The language litmus harness
keeps its in-memory examples and original diagnostic locations.

### Differential tests

From `compiler/`, `cargo test -p proverb-driver --test organization`
compares the manifest-backed compiler with `rustc` on visibility,
module files, re-exports, and small cyclic glob graphs. Where lookup
succeeds, distinct return types identify the function selected. The same
test target checks Proverb's dependency exposure through signatures,
associated items, contracts, and C layouts.

Build the Lean reference with `cd lean && lake build reference` from the
repository root. Then run
`cargo test -p proverb-driver --test organization -- --ignored` from
`compiler/` to check the generated visibility, glob, and exposure cases
against Lean as well. CI runs both commands. On disagreement, the suite
prints the case and retains the generated inputs under the temporary
directory for reproduction.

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
Library exposure follows public aliases and declaration references through
associated types, method signatures, models and contracts. The closure includes
client-selectable implementations in private modules. Published C signatures and
layouts have an independent check in libraries and executables, including
private fields that the C header must lay out.

`proverb features` prints the feature requests for the selected manifest
graph. It shows root requests, local group inclusion and dependency and
forwarding edges with the requesting target and manifest table. Use
`--test` to compare the production and test graphs, or `--json` for structured
output.

`proverb test` checks unit and integration targets with cfg(test) and runs
the selected tests. After their results it checks the production targets,
including when listing or filtering tests. A mistake there fails the
command. If a target with tests has an error, the command stops at it. A
diagnostic that several targets have is printed once.

The check of a library with its tests is also that of the library without
them where the tests only add to it. `pipeline/additions.rs` decides this
from the names of both selections: every declaration of the library is also
in the test build, none of them names something that is only there, itself or
through what the compiler generated for it, and the tests implement only
traits or types of their own. The command then prints the warnings that only
the library has, about imports that only tests use. In all other cases, and
for a binary, for a library with other dependencies in its tests and with
`--verify-incremental`, the library gets a check of its own. `library-check`
in the timings counts one reused or one recomputed, and `compared-files` the
files that were looked at. A session keeps what each file says of this.
The runner builds one executable per target and invokes selected tests in
fresh children. A passing test needs a successful outcome and exit. The
runner finishes the selected tests in a failing target. Use `--no-fail-fast` to
continue to later targets. Failed tests display up to 8 KiB each from their
separately spooled stdout and stderr. Output from passing tests stays hidden.

When a direct call to the built-in `assert` aborts, the runner also
reports the file, line, column and source expression of that call when
available. The JSON `finished` event then has an `assertion` object with
`file`, `line`, `column` and `expression`. The expression is source code.
The runner never evaluates it again or formats its operands. Explicit
aborts and missing or ambiguous source locations retain the process
diagnostic alone. The optional location has no effect on pass or fail.

For example:

```sh
proverb test --test public_api
proverb test --lib parsing::empty -- --exact --require-match
proverb test --no-fail-fast -- --test-threads 2 --timeout 10s
```

The runner invokes a checked `std::test::Termination` conversion on each test
result. Unit, custom reports, and `Result<T, E>` with the designated conversions
are supported. The current `TestFailure` carries a numeric error code.
Tests may require entry roots by value. Owned text diagnostics,
test assertion helpers, remaining bang forms, remote candidate selection,
Git and lock protocols, and host tasks remain implementation work. Unsupported
manifest behavior is diagnosed. Build progress is reviewed in PR #72.

Manifest commands keep local artifacts in `target/proverb-cache` at the
workspace or standalone package root. Each process parses the files of the
package, all of them at the same time. Test invocations reuse typed
bodies and test registration when their inputs agree.
Production and test contexts select separate declaration sets. A live
session can also reuse elaboration and proof results across requests.

Where Cranelift is the default, development tests compile the target with it and link
a small C launcher. A changed body can reuse other functions' native code.
A filter change can reuse the same native object. The linker and fresh test
children still run. Use `proverb test --timings` to see phase times and reuse
counts.

`abort!()` is available in source builds. It has type `!` and lowers to process
termination in each backend. The compiler also supports `cfg!(...)` in selected
manifest source and the existing logical `unfold!(...)` form.

## Chapter 13 test execution

`proverb test` elaborates the generated report wrappers in their
own modules. The compiler checks a test target as a whole before it applies
filters, and production targets after the results. It checks each report's two fields and retains the verified
runtime interface for root selection. A selected static brings its stored
function addresses into the executable closure.

Within one test command, compatible production and test targets share
lowered library functions. Each target still checks Core and verifies
its own linked interface. The driver releases the batch cache before
launching tests. Use `--timings` to inspect the per-target
`erased-instance` counts or `--verify-incremental` to compare the batch
link result, including errors, against a fresh serial run.

A Chapter 13 test can list the root permissions it needs, once each by
value, just like `main`. For example, `#[test] fn check() needs(Abort) {
assert(true); }` uses `std::perm::Abort`. The generated wrapper forwards
those permissions and is checked as an ordinary caller. Calling the test
from source still requires the declared permissions. Invalid roots fail
even for an ignored or filtered test.

### Results on disk

The daemon has the results of earlier commands in memory. For the daemon
that comes after it, it also writes them to a
[Gravel database](../../../jitter/store/README.md#gravel) in
`target/proverb-cache` of the workspace or standalone package: typed bodies
and signatures, checked components, proof plans and compiled functions.
A command that does not use the cache neither reads nor writes any of them.

- They are written while no command waits: after each command has its
  answer, and when the daemon ends. A daemon that starts waits for the
  one before it to finish that.
- Every key names the compiler, the target and all that the result was
  made from. Nothing is accepted because of what the database says. A
  typed body is checked by Core again, and the kernel checks a proof that
  was rebuilt with a stored plan.
- The database has a size budget, `PROVERB_CACHE_BUDGET`. Over it, results
  go in groups that were written together, the group that was read or
  written longest ago first. What a daemon has in memory it does not read,
  so that does not count as use.
- If the folder is deleted or a file in it is damaged, the daemon begins a
  new database. Without one it still works, and says so once.

For typed bodies and module signatures, a source revision can have several
recorded dependency lists. The type checker consults those lists for
current answers. Each key includes the ordered queries and their answers.
Equal answers to different queries, including empty implementation sets,
cannot substitute for each other.

`--verify-incremental` compares the filled program or rejection against
a serial check.

### C headers

Each `import c "x.h"` block is checked against its header by the C compiler. The
daemon keeps what the host's compiler accepted, with the size and times of
every file that it read, and runs it again when one of them is another file,
or when a file is there now that it would have read instead. A toolchain
from a lock file and `--verify-incremental` always run it.

### Tests in memory

On Linux (x86-64 and 64-bit ARM) and macOS (Apple silicon) a development build
runs tests without an executable, with
[Jitter](../../../jitter/README.md). `--aot` writes one instead. With
`--release`, `--jit` requests optimized code.

The driver checks the selected closure before it creates an image. Direct
calls, unit, boolean, character, signed and unsigned integers through 128
bits, the bits of floating-point numbers, and struct and enum values are
supported for a subset of operations. So are allocating and freeing: a test
has the C library's allocator to itself and can map as much as an executable.
Internal callbacks can also take or return these values. Jitter can read
and borrow immutable statics, including method tables with size, alignment
and function entries. Each nonempty static has one address across readers
in a process. The driver validates the selected initializers up front. The
`jitter-data` row counts previously validated and freshly checked nonempty
initializers. A verified selection with unchanged static inputs can reuse
byte offsets and gate names. Each image gets its own deferred loaders and
addresses. An initializer retains the verified program and shared layouts.
Its first reader triggers the AOT byte writer. Function pointers in a table
are the addresses of gates, so placing it compiles nothing. The image
provides the [memory and division helpers](../../../jitter/README.md#embedding),
the slot stack and the abort handler. A target with a function that C can
call or an unsupported instruction uses AOT. So does `--no-run`. A
failure after launch never causes an AOT retry.

In the timing report, `jitter-link` counts the functions that an earlier
image already linked and those linked for this one, and `jitter-object`
the objects that were stored and compiled for that.
`jitter-fallback` indicates selection of AOT before execution.
Checking and batch erasure still precede launch.
The compiler supplies a pinned revision. Import checks use its declaration
index. Only first demand constructs the local signature, type and import
tables of a [unit](../codegen/README.md#units) and fingerprints them with
the instructions. The `jitter-unit` counters distinguish
eligible functions from the subset requested. `jitter-directory` counts reuse of the selected symbol
index. `jitter-qualification` counts individual bodies whose eligibility
survived verification. The driver creates request handles only for
symbols resolved in this image. The `jitter-plan` row separates reused and newly localized
functions on this request. The `digest_only` field of `jitter-unit` counts
the subset resolved using a retained fingerprint without binding a plan
to the request.
Reusing the exact verified revision preserves
the local signatures, relocations and fingerprints for previously requested
functions. After a verified local patch, unchanged functions can reuse
those recipes if all imported signatures and exports still match. A
full relink discards the table, even if some native objects still hit.
These counters exclude the earlier whole-target checks.

Use `proverb test --json` for line-delimited compiler diagnostics and
harness events in one stream. The harness option `-- --format json`
applies only to events. With `--no-run`, a successful test target emits
a build event and no guest is launched.

### Repeated test requests

Run `proverb test --session --timings` to keep a Chapter 13 compiler in
memory. The package, filters, target and
profile come from the command line. Send one line containing `run` on
standard input after saving an edit. Wait for a JSON line with
`"event":"revision-complete"` before editing again. Its one-based revision
number counts requests in this process. The `success` field covers all
targets and tests. A failed check or test leaves the process ready for the
next request. Closing standard input exits with the last request's status.

For an in-memory change to one module in a manifest package, send a line
like this after revision 1.

```text
run {"base":1,"path":"src/lib.prvb","start":19,"end":20,"text":"123"}
```

The half-open byte range refers to the preceding request's clean raw
parse. Paths resolve from the driver's working directory. All targets
use the replacement and the source file stays untouched. Further range
requests can edit that same module again. Each request overrides just one
path. Other paths and a plain `run` read from disk. Scripts with embedded
manifests are disk inputs. A stale base, an unavailable parse, a reversed
range or a boundary inside a UTF-8 character is a protocol error (exit 2).
After a syntax error, resume with a plain request.

With Gravel enabled, an eligible complete run also returns a `snapshot`
ID after its targets publish the same checked source revision. In a
new process using the same package, compiler, configuration and store,
the first request can edit that saved revision. Substitute the returned
64-digit hex ID and use byte positions from the saved source.

```text
run {"base":0,"snapshot":"<ID>","path":"src/lib.prvb","start":19,"end":20,"text":"123"}
```

This request pins **all** module contents, including files that have since
changed on disk. Manifests and the paths of selected modules must still
resolve. An obsolete ID, missing required page or unsupported edit fails the request. Use a
plain `run` to compile the current disk state. The ID names the last complete
base, so further fresh processes can propose independent edits against it.

A name filter such as `proverb test --session --timings parse` selects what
runs. It cannot remove a checking obligation or change which diagnostic
appears first, and it does not order the work: a test runs only after its
whole target has been accepted, so checking its functions first would gain
nothing.

The session shares raw module parses across targets by path and exact
text, before configuration or wrapper generation. A single edit inside
a top-level function or an impl method may reparse it alone and shift the
remaining syntax. Other edits use the file parser. For an integer
expression edit that keeps all tokens, spans and nesting in place,
the parser shares the immutable element array. A target may then reuse
the physical root's selected syntax under the same configuration and
package identity. In a live session, an eligible body splice can also
update both the selected root with its external module declarations
and the root handed to resolution without those declarations. The
loader still discovers external files and checks canonical paths and
package boundaries. A moved module binding invalidates resolution.
Dependency and test bridge metadata require unchanged sibling inputs
and no generated test wrappers in siblings. Inline modules and spec
blocks keep the ordinary path. With `--verify-incremental` the driver compares clean
raw syntax with a fresh parse, including comments and offsets.

For eligible runtime body edits, each producer
identifies its exact output and reports changes against one parent.
An unchanged declaration environment alone cannot identify a predecessor
after an error. Typed export and elaboration patch shared pages only
when the parent matches and all required summaries remain valid. Core
derives its own changed rows from the program, compares admission inputs
and checks replacement bodies before advancing. Any failed guard falls
back to the ordinary path. No parent chain is needed to find edits.

For an in-memory range replacement, `SourceText` shares the bytes before
and after the edited function. It stores a contiguous copy of that
function and records the original byte range against a weak reference to
the previous physical revision. Module loading, resolution and resident
typed exports share this storage. A test target appends its generated
suffix separately. Both suffixes must agree to reuse the physical change.
The parser still requires a clean function with the same opening and
closing delimiters. Without an exact parent the compiler compares bytes
or reparses. Disk input still reads the physical file.

Node reads borrow a slice within a piece. The selected source key streams
spans that cross pieces, including enclosing impls. A consumer requesting
a contiguous string can materialize one on demand. The piece index grows
with distinct edited functions. A piece can retain the original allocation
until its last range disappears.

A clean live syntax tree shares its original packed array and function
directory. A validated replacement stores elements relative to the start
of the function. The directory maps a source byte to a function by binary
search. A sorted table holds the current slice for each edited function
and the cumulative node and byte displacements after it. A read translates
the start and end independently, so an enclosing impl can span multiple
edits. Replacing the same function again replaces its slice. Updating
the table still costs work proportional to the number of distinct edited
functions since the last full parse. Serialization and formatting can
materialize a packed view. A width change inside a function excluded by
configuration can also require copying the selected layout.

For a structural edit the parser records a weak reference to the prior
layout and the bounds of one replaced block. A new attribute, configuration
expression or nested declaration in the block requires fresh selection.
Selection and test report generation can carry a splice forward when the
same function is still present. Report generation also checks for source
names that could collide with its generated names. The loader can keep
the raw layout of a leaf module even when it rediscovers its parents.

After selection and report generation, cacheable live targets can give
each top-level function, struct, enum and impl header a range of 4,096
node addresses. Each direct impl member and the closing brace have
independent ranges. An edit to a method moves packed indices but leaves
sibling addresses stable. Use `subtree()` to visit allocated nodes across
ranges. Each function is contiguous. Other top-level items, oversized
regions and files exceeding the address budget keep dense numbering.
Generated comparison declarations can append a dense suffix. Expansion
prevents live resolution reuse. Stable declaration identities still come
from the identity index.

The resolver re-enters the enclosing impl scope, including generics and
associated names, and replaces just the changed method's uses. The typer
retains data and impl header jobs alongside body jobs. Elaboration maps
export positions to runtime slots by identity and validates body names
before allowing replacements. A header consumes no runtime slot.
A resolver item and a function signature retain their original declaration
start. The current tree supplies the new start on lookup. A concurrent
cache owns translated rows for the current revision, including variant,
parameter, return and needs spans. Serializers and whole-table signature
readers see a current snapshot. Data signature spans and filled defaults
still move eagerly within the affected file. The signature table must be
private and clean.

A clean declaration validation result is reusable across direct body
replacements in the same header environment. The driver rechecks changed
blocks for elision. Foreign blocks and client initializers disable this
shortcut because the former can require every call site and the latter
carry separate checking obligations.

The header dependency graph stays shared. Absolute shard keys and the
portable export namespace are invalidated. The direct parent must match,
each edited function must still pass checking, and its interface must
remain compatible. The ordinary resolver rebinds one changed function.
A change to imports or assumptions needs file-level resolution. Typing
updates that function’s calls along with its tree. A changed call summary
in a target with pending trait imports requires the ordinary reduction.
The display-only local spans for `--types` stay out of the live execution
snapshot. Incompatible layouts and shared snapshots use ordinary replay
or fresh checking. After fresh
resolution, exports can still be validated individually. In both cases
`relocated_exports` counts retained exports across the displacement.
The `resident-signature-positions` timing covers advancing the private
session table. The `position-work` record reports the translated headers
and bulk signature reads observed before elaboration, then the translated
names, retained function regions and packed copies observed at frontend
completion. For a range edit, `source_splice` reports the replacement
allocation in bytes, the number of pieces and whether a contiguous view
was materialized. These measurements exclude runtime preparation.

Core maps retained proofs to unchanged body slots only after checking
the directory and the environment. It replaces or drops the edited
body’s solutions after a successful check. A rejected revision leaves
the previous proofs available for a repair. Replaying retained proofs
can still visit all bodies that need substitutions.
Diagnostics resolve identifier nodes in the current tree. Header probes
continue to use current directories.

The `resident-bodies` and `elaboration-ready` timing records count
`visited` jobs. `admission-work` counts `body_jobs`. Their `sparse`
flag indicates a page update, which can also require a validation scan.
`module-revisions` reports file hits and successful single-function
reparses. `parse-files` also counts full file parses among misses.

Each request reads the manifests and checks the requested source snapshot. Separate sessions
check test targets before filtering, and production targets after the
results. The driver keeps the term store, raw elaborated declarations, checked solutions,
lowered instances and verified interface per target. Dropping a target
releases its session. At 64 store layers the driver replaces the target's
term store to bound the cost of searching past revisions. This restarts
elaboration, growth checking, admission and publication. Source records
and typed exports own their terms independently. They still require
the usual target, namespace and dependency checks.
Deferred elaboration uses the retained environment’s immutable terms.
After a parallel check, Core rejoins the reducer's terms to their original
store if the workers have released it. Rechecking a body under the same
environment therefore does not consume a layer per edit. Distinct terms
can still accumulate in the active layer. The depth limit does not bound
resident bytes.

On session startup the driver can hash the running executable and
prepare the embedded frontend prefix alongside loading the checked library. Bundled source files parse concurrently
before ordered module discovery. Core and elaboration decode in separate
overlays over one validated frozen term store. Every decoded
term ID is still checked. The first timing report
records the combined wall time as
`session-startup`, outside the request clock.

### Checked declarations on restart

A library check or test runner using Gravel can omit unrequested
monomorphic free functions before resolution. The unit is one closed
library, including external module files. Each consumer, production or
test configuration, compiler, target and package has its own directory.
The compiler publishes the directory only after a complete warning-free
source check and successful downstream validation. Use a trusted local
cache as for other build artifacts.

The directory records module paths in loader order, declaration boundaries,
the end of each eligible function header, roots and a sorted lookup table
of name fingerprints. After resolution the driver translates direct function
and module uses into declaration slots. Indirect uses retain a conservative
set of matching candidates. Production and test graphs can differ because
the production configuration excludes test bodies. Their common source ID
covers ordered paths and bytes. Each target binds the ID to its own page
hashes and configuration. Empty edge lists take no extra reads. On restart
unchanged declarations follow their saved edges directly. Only the edited
declaration probes the name table, once per distinct identifier fingerprint.
A packed array of bucket boundaries narrows each probe to a contiguous
range of about 128 names on average. Hash collisions retain all candidates.
A slot has meaning only in that revision. A fresh
request verifies selected module discovery and order and reuses the parser's
single-body edit check. No header can change. An ordinary runtime caller
sees the same declared interface and need not be restored solely because
it called the edited function. The driver always visits the edited item,
including an uncalled private function. It follows references from each
active declaration's signature and current body. New uses activate every
matching function, including homonyms and fingerprint collisions. The
ordinary resolver still decides what each occurrence denotes and checks visibility.

The roots include test declarations, other attributed functions, generics,
types and inherent implementations. Pinned edits locate a module by
path hash and exact path comparison. Ordered indexes locate declarations
and parent module bindings. The driver reconstructs ancestor paths and
referenced modules in loader order, leaving unrelated module records
unopened. The `checked-components` timing reports `available_modules`,
loaded `modules` and decoded `module_records`. Ordinary disk requests
still check all files and module declarations. Public functions
can be omitted only because these consumers produce no public library
artifact. Logic, trait implementations, nested functions, imports, derives,
conditional compilation and foreign declarations use the complete path.
A complete build, Core export, type dump, trust report or independent
verification requires all source inputs.

Each 8 KiB page is immutable and content addressed. The root stores up
to 128 hashes. Larger records group hashes into immutable 4 KiB blocks
recursively. Opening the root allocates no per-page state for unopened
branches. Each lookup verifies the length and digest of the branches
it loads. A checksum binds the ordered root hashes and source revision
ID to the configuration key.

The v7 layout places variable-length dependency edges after the name
index and source text. Changing the number of test edges leaves those
tables at the same offsets. Older archives require a new complete run.
A restart or an explicit edit restores a part of the test target. The
library has no archive of its own if its tests only add to it. What a restart
can restore has no attribute but `#[test]`, so the restored part shows whether
that is still so. If it is not, the library is checked from its source, which
an explicit edit of a saved revision refuses.

Readers verify requested page contents. Missing data on an ordinary run
causes a cache miss. A plain disk run reads the current source bytes,
compares aligned ranges against the recorded page hashes and fetches
partial pages and changed declarations as needed. It never infers
equality from timestamps. The base remains fixed until another complete
successful check. Changes to two bodies against that base require the
full path.

An explicit saved revision supplies the source for all module files.
The driver reads the page directory, searches the packed tables and
parses only requested slices. The compiler uses local coordinates in
a compact view of these slices. Diagnostics translate labels and edits
back to the original positions and can request additional source pages.
If those pages disappear, the diagnostic identifies the selected view.
The next in-process request can return to full live state. Projected
syntax never seeds the complete module parse cache.

### Typed revision pages

A new daemon can restore a **typed revision snapshot** from the database.
Each page covers up to 128 jobs in the current target configuration.
Its key hashes the ordered file and declaration identities. The value
holds portable body bytes, source digests and the dependency keys and
answers recorded by typing. Each row must match the current identities,
content and dependency answers before decoding against current declarations.
A shared offset table lets each worker restore only its requested row.
The declaration directory points into a page-local table of distinct
body payloads. Equal bytes may occur under different identities and
read sets. Only a worker that validates its own directory entry may
request the body. The first such worker materializes the portable bytes.
When at most half as many distinct payloads as jobs are present, the
page also shares a lazily decoded template. Remapping always uses the
consumer's current type arena, name bindings and syntax positions.
The driver still reads a complete page from the store.
Missing pages batch history reads. Stale rows use point lookups.
The ordinary per-body cache handles misses, including partial publication
and edits. No page stores proof judgments or process-local term indices.
Resolution, typed export, elaboration, Core checking and erasure still run.

The `resident-bodies` counters report `restart_pages` examined,
`restart_matches` passing input checks before decode and `restart_writes`
queued. `restart_recipes` counts distinct payload slots on disk pages
and `restart_loaded` counts slots requested by at least one consumer.
`retained_bytes` counts logical body bytes before sharing. The snapshot is a base
for subsequent edits. Only a missing page
or one with fewer than half its eligible inputs matching is repacked.
Pages above 1 MiB are skipped. A warm target bypasses the page directory.

The first load of a production target can seed its portable body directory
from the corresponding test target. Both use the same item
namespace in the database. Each lookup checks the archive, declaration, content and
current dependency answers, then decodes in the test namespace. The
sibling supplies no numbered exports, source positions, signature tables
or proof decisions. Once initialized, each target advances independently.

A session keeps the last Jitter image, with everything that was linked for
it. A request for the same immutable published program, the same selection and
identical test bridges uses it again while its worker is alive. Each test
still has a process of its own. A changed publication releases the old image
before patching the program so a retained reference cannot force a full
program copy. An execution failure never triggers a retry.

`jitter-runner` counts reuse of the whole image and `jitter-factory` reuse
of its worker. `jitter-plan` and `jitter-object` count work for this request
only. For a changed program, the image starts with new slots in the memory
of the same worker. A function whose fingerprint is as before needs no
object, because its body is still there. New data has a new address, so its
readers are linked again, from stored objects.

For a differential check use `test --session --verify-incremental`.
For each target that reaches live elaboration, a serial check starts
from the same resolved package and library. It rebuilds typed trees
without worker exports or cached bodies and compares the unfilled
Chapter 13 program and source origins or the exact elaboration error.
It then checks proof solutions or the exact rejection without the live
judgment cache. After successful admission it independently erases and
links the program, republishes test bridges and verifies the interface.
A discrepancy reports P0906, drops the session's target state and stops
that request before launch. The extra timings are `verify-elaboration`,
`verify-admission`, `verify-erasure` and `verify-publication`. The two
paths share the term interner. The guest runs only once.

In both one-shot and live test builds, `--verify-incremental` also runs
`verify-projection` for selected tests. It collects the selected report
bridges together from checked Core and verifies the resulting interface.
For closures eligible for native units, it compares packed bodies by
symbol and compares initializer layouts, values and function references
against the selection from the full link. Both sides use private plan
tables. For other closures it compares the preparation error or AOT
eligibility only. The `projection-size` record gives the distinct report
count, projected and full function counts, and whether the native unit
comparison ran. The full build still checks unselected declarations.
These counts include functions behind an untaken branch.

With `--timings`, the completion event includes the ordered stage records.
`module-signatures` counts files reused from either memory or storage.
A live manifest target can retain one resolved environment and its
numbered declaration tables. `resolved-environment` reports a hit only
with the same library prefix, package graph and module inputs. The driver
still reads and selects the current source. The resolver compares tree
shape, positions, comments, ordinals and text. Literal replacements in
functions and methods can retain bindings. A structural splice requires
the parent and resolver checks above. Header changes require fresh
resolution. Local
functions, expansions, resolver diagnostics or a still-borrowed snapshot
also disable this path.

`declarations_reused` in `resident-bodies` indicates reuse of identities,
signatures and their revision tables. This requires the same live resolution
epoch, type prefix and target. Each body still needs matching source and
valid reads. The function number selects a candidate only. Portable
entries can move by identity and reads of body contents still require
current revision checks. A failed body check blocks execution even for
functions the selected test never calls. `--verify-incremental` resolves
the current inputs independently for comparison and rebuilds declarations.

The `signature_hits` field of `resident-bodies` counts the subset that
skipped decoding. A live target saves the portable signature fields on
fresh collection or on a storage hit, before checking class arguments.
It retains the file and item numbers used by that revision. Subsequent
requests validate the file inputs, recorded reads and every saved number
before copying signatures for merging. A changed number forces remapping
through the portable entry or fresh collection. Storage bytes exclude
the in-memory signature tables.

`typed-export` reports function trees retained and rebuilt. A live target
can retain a warning-free runtime or logical export together with its local
summaries, call sites and visibility edges. The declaration must still
match its source and all recorded reads. Reuse also requires the same ordered
declarations, signature text, syntax positions, resolutions, module layout
and target. A header change anywhere can invalidate all these trees.
A position change can leave a portable body reusable through remapping
while forcing fresh export. The live tree never goes to disk.

Live elaboration holds the same immutable declaration tree as the typer.
A shared allocation establishes tree equality. Independently produced
trees still compare structurally. On an equal replacement the cache
adopts the current tree so the old one can be released. Environment,
dependency and store checks apply in both cases.
Logical definitions and runtime functions use the same portable typed
body record. The checker distinguishes their roles when decoding. A
permission step uses runtime typing even if declared with `logic`.
Replaying a logical body restores its types, calls and exposure edges.
Each build still checks visibility and admits the current equations and
proofs. `--verify-incremental` repeats typing, compares the recorded
dependency questions and encoded results, and compares retained exports
with fresh exports.
In `resident-bodies`, `retained_bytes` covers portable payloads and
`source_bytes` counts selected source text used for exact spelling
comparisons. Each live target holds one snapshot per client file with
retained exports. Unchanged files can share the previous allocation.
Individual exports never pin old source files. Live trees and indexing
structures cost additional memory.

`finite-instantiation` counts the checks of `gen.recursion` that kept
what an earlier one found and followed no new instance. The check runs
before any execution roots are known, on every function, and keeps what
each one needs. An edit follows again only the functions whose bodies
now need something else, and what those lead to. A literal changes
nothing, and a changed type argument counts as a miss, also in a body
that nothing reaches. When a signature, a trait or an implementation
changes, everything is followed again. Production and test targets of
one command share what they keep, and each live target has its own.
After an error nothing is kept.
With `--verify-incremental`, `verify-growth` starts from nothing on each
hit and compares.

`admitted-logic` counts whole environments. `admitted-definition` counts
individual logical declarations outside the pinned library. A live check
retains judgments from the last successful revision in the same store
lineage with the same inductives and reserved names. An edited opaque
value is checked at its original position. If its statement and opacity
are unchanged, following definitions can keep their judgments. A change
in name, order, type, opacity or transparent body requires checking the
remaining suffix. A failed attempt leaves the previous admission intact.

Look for `elaborated-decl` (client declarations), `checked-body` (client
bodies), `erased-instance` (including library instances), `linked-instance`
(functions relocated into the current image), `verified-type-table`
(reuse of the runtime type index and layout cycle checks), `verified-foreign`
(reuse of the C interface and export checks) and `verified-interface`
(one per target). A first build of several test targets can report reused
erased instances from one before. Only frozen library functions at
store-independent arguments can cross this boundary. Both targets check
their own program and link their own image.

Reusing a declaration requires
the same typed input, including source node numbers, the same elaboration
environment and a compatible term store. The `elaboration-ready` job
count is the subset of those hits prepared on type workers and accepted
after validating the environment. The separate `fresh` count measures
changed runtime bodies elaborated on type workers and accepted by the
ordered reducer. They count as elaboration misses.

Core indexes callable signatures once per check. It rejects duplicate
names across ordinary and erased functions
before matching bodies. The kernel workers share that index. Ordinary
signature reads use declaration positions within the current namespace.
Every other source must still match in full for body reuse. Provisional
lookup during elaboration precedes namespace validation and keeps its
first-match behavior.

When preparing a test executable, both AOT and Jitter use the verified
image's export index. The `runtime-closure` row counts whether preparation
reused the last traversal of calls, function addresses and static references.
Reusing an entire AOT executable bypasses preparation and has no such row.
The roots must match in order. A local patch can preserve the result if
the publication and imports match, every changed selected body keeps
the same outgoing references, and no selected static changed. A new
binding is always checked against the current declaration, even on a hit.
Pinned requests keep their own selection when a filter or revision changes.

When a runtime header matches and the function names no other path, its
type worker can elaborate the new body in a private store based on the
last environment. A caller can also start early when both resident typed
bodies have the same archive and slot, ordered dependency keys and answers,
and identical path and type tables. This scheduling hint holds weak
references. Losing either record sends the job to the ordinary pass.
Both paths use the same elaborator. The reducer accepts
early work only under the very same environment and ordered declaration
snapshot, after checking the library prefix and term-store lineage. It
imports new terms in source order. A different header elsewhere, stale
snapshot or provisional error sends the body through normal elaboration.
Only that pass can diagnose a failed speculative job. Core still checks
the result and execution waits for admission of the complete target.

The same record's `environment_reused` flag says whether the workers
confirmed the complete ordered input to the client environment. An ordinary
runtime block can change independently. The type exporter records the
lengths of the path, type, term and local tables before emitting that block.
Changes confined to body entries can keep the environment. Contracts,
signature locals, language items, explicit body openings (including the
paths they resolve to), logical definitions, the library prefix and
term-store lineage all participate in validation. Changing the block still requires
elaborating and checking that function. The preparation time is included in
`typecheck`. When comparing runs, add its time to `chapter13-frontend`.
Linking and signature filling still run. A rejected proof can leave raw declarations available for
the next request without changing the last admitted bodies. A body hit
still involves comparison and applying retained solutions. A changed
body still incurs global validation, relinking and interface checks.
An interface hit requires the identical immutable linked program and
the same mapping from generated report functions to exported names.

## Formatting

```sh
proverb fmt
proverb fmt --all --check
proverb fmt --diff src/
proverb fmt --stdin-filename src/main.prvb - < src/main.prvb
```

With no arguments, format the nearest package. At a virtual workspace root
or with `--all`, include listed workspace members. Outside a package, start
in the current directory. Explicit directories select `.prvb` files recursively.
Directory discovery skips symlinks, build and dependency directories,
generated sources and `//~` fixtures. Pass a fixture by name to format it.
Regenerate generated files from their templates.

A directory may contain `.proverbfmtignore` with one literal relative
file or directory path per line. Blank lines and lines starting with
`#` are ignored. Rules apply when traversing that directory. Explicit
paths start a fresh scan. Without a manifest, the default scan includes
nested packages. A package scan stops at nested manifest boundaries.

The parser supports explicit modules. A dash reads stdin and writes formatted source to stdout.
`--stdin-filename` supplies the diagnostic name. Use `--diff` for a unified
diff or `--check` for a list of files that would change. Both leave source
untouched and return 1 if changes are needed. Success returns 0. Errors
return 2 and leave the affected file alone. Other files can still be formatted.

See [proverb-fmt](../fmt/README.md) for layout rules and preservation checks.

## Standard library tests

From the checkout or any subdirectory, `proverb test --std` loads
`std/lib.prvb` from the nearest checkout with `cfg(test)` enabled.
The compiler provides foundation. No package manifest is needed.
Use `proverb test --std -- --list` to discover names and
`proverb test --std FILTER -- --require-match` to run a selection.
The command uses the usual test harness and accepts `--release`.
Package selection, custom configuration, features and live sessions
are unavailable for this target. Build and check retain `--std DIR`
for selecting a replacement library.
### Library roots in a saved test revision

Version 8 of the checked component index binds one closure flag to the
checksummed directory of each target. Only a complete live link followed
by successful interface verification can publish positive evidence.
The test session consumes it only after validating the corresponding
body projection. Compiler image, target, package configuration, consumer,
release policy and backend participate in the key. Sibling targets may
share immutable source pages but never inherit the other's flag.

When erasure validates the library prefix and extension again, it can
omit disconnected library roots. Otherwise it collects every root.
Complete outputs and incremental verification continue to use the full
path. A projected request cannot publish a new base from a partial graph.

# Compile-time log

`log.jsonl` holds one line per recorded run of `cargo xtask bench`, oldest
first. A run times the core checker on generated programs of known size and
is recorded with `cargo xtask bench --record --note "<what changed>"`.

A line has the date, the commit it was measured at (`+changes` if the tree
had uncommitted changes), a note, the machine, and `results`: one entry per
program and configuration.

| field | meaning |
|---|---|
| `stage` | `core-check`, `parse`, `resolve`, `types` or `elab`; entries from before there were stages have none and are `core-check` |
| `stage` (`erase`, `backend-c`) | erasure of checked/prepared functions, or C generation from prepared IR; `check_ms` is the named stage's time. JSON serialization and the external C compiler are excluded |
| `stage` (`backend-prepare`) | runtime IR verification, foreign publication validation and trusted binding checks; measured independently of C text generation |
| `prepare_ms`, `output_bytes` | for the runtime stages: core checking plus immutable declaration preparation, reported separately; generated C bytes, or zero for the unencoded erased IR |
| `program` | which generated program; `fns`, `units` and `scoped` say how it was generated. For `parse` it is `source`: every litmus program, one after another, repeated to four megabytes |
| `lines`, `lines_per_s`, `mb_per_s`, `elements` | for `parse`: lines of source, the rates, and the nodes and tokens of the tree |
| `files`, `errors` | for `resolve`, `types` and `elab`, whose program is `package`: every litmus program in a module of its own, the whole in 200 directories. `errors` counts what is reported, since some litmus programs use names nothing declares and some are meant to be rejected. What comes before the stage measured is done first and not measured |
| `stmts` | statements in function bodies, not counting blocks and `skip` |
| `bytes` | size of the serialized program |
| `checker` | `interned` is the checker the compiler uses; `reference`, in older lines, is a checker that mirrored the Lean model line for line and is no longer built |
| `threads` | threads the checker was allowed; 0 means all the machine has |
| `parse_ms` | time to read the serialized program into memory |
| `check_ms` | best time of up to five runs of the checker alone |
| `stmts_per_s` | `stmts` divided by `check_ms` |
| `rss_kb` | peak memory of the measuring process, which holds the parsed program and nothing else |
| `instructions` | instructions executed by one check, counted by valgrind; only for a compiler's checker on one thread, and `null` where valgrind is not installed |

The programs are described at the top of `compiler/xtask/src/bench.rs`.
`small`, `medium` and `large` have short functions and differ in how many;
`long` has few functions of about 1,500 statements each; `wide` is `long`
with no local ever going out of scope. The last two exist to show any cost
that grows faster than the length of a function.

Times from different machines are not comparable. Compare lines with the
same `machine`, and when a change is measured, record the run before it and
the run after it on the same machine. On a shared machine a time moves by a
fifth from one run to the next; a count of instructions does not move, which
is why the gate below uses counts.

## The gate

`cargo xtask bench-gate --base <ref>` checks out the base beside the working
tree, builds both, and counts the instructions the core checker executes on
`small` and `long`, the parser on `source`, and name resolution, type
checking and elaboration on a `package` of 20 copies, in each. It fails if any costs over 5% more here
(`--limit` changes the figure). Both sides are built and counted on the
machine that runs the gate, so the comparison does not depend on which
machine or compiler that is. If the base cannot be measured on these
programs, because it predates the bench or reads another serialized form,
the gate says so and passes.

## What the log does not show

Reading the serialized program takes longer than checking it: the second
column of times against the third. The serialized form is what the model
and the compiler exchange in tests, and what a certifying build would hand
to the Lean checker; a normal build will pass the core between stages in
memory. About two fifths of the instructions the checker executes are
spent turning the names of a function body from text into numbers, which
is also work a stage that hands over a body in memory will not repeat.

## Backend pipelines, including C compilation

`cargo xtask bench-backends --record --note "<what changed>"` records
`backends.jsonl`. `--functions`, `--units`, `--threads` and `--runs` control
the workload (defaults: 100 functions, seven units, all workers, three runs).
It uses the core workloads above, with public scalar entry wrappers for every
generated function so the external C compiler must process their bodies.
Each sample compiles a fresh PIC object and links a shared library with all
symbols resolved. There is no incremental cache; OS caches are not flushed.

Each backend/profile sample records these nonoverlapping wall-clock stages:

| Field | Work |
|---|---|
| `check_prepare_ms` | Core checking and immutable erasure declarations |
| `erase_ms` | Function erasure |
| `backend_prepare_ms` | Runtime IR verification, publication and runtime bindings |
| `codegen_ms` | C text emission, or native layout, ABI preparation, lowering and parallel machine-code generation |
| `object_ms` | Native relocation/object assembly and serialization; zero for C |
| `c_compile_ms` | External C compilation, including process startup; zero for native codegen |
| `write_ms` | Writing generated C or native object bytes |
| `link_ms` | System linker driver, including process startup |
| `total_ms` | Entire sample, including unclassified driver overhead |

The log includes compiler versions, host target, machine, thread count,
profile, every run (not just the best), and source/object/artifact sizes.
Core input generation is outside each sample; this is a backend measurement,
not a source parsing benchmark. C compilation uses `-O0`/`-O2`; Cranelift uses
`none`/`speed`. These names do not imply equal optimization quality or runtime
performance. Overflow checks remain present in every configuration.

The generated corpus uses the test-only `mint`/`redeem` bindings. Their tiny
C implementation is compiled **once**, shared across all samples, and recorded
as `fixture_bindings_compile_ms`. It is excluded from sample totals. Production
native memory primitives do not require this fixture C compilation. Set `CC`
to the C compiler/linker-driver executable to measure another toolchain.

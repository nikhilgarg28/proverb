# How the compiler reads the standard library

- **Kind:** decision
- **Status:** open
- **Rules:** `mod.std`, `mod.prelude`, `mod.std.builtin`

## Question

The compiler now reads `std` with every program and takes the prelude from
it. Doing so needed three choices that no rule or record makes. Are they
the ones wanted?

## The choices

| Choice | Made | Other options |
|---|---|---|
| Where the compiler finds `std` | It carries the source it was built with: `proverb-std` embeds every file under `std/` at build time. `proverb --std <dir>` reads another copy instead | Look for it beside the compiler, as Rust's sysroot and Zig's library directory do; or have every command name it |
| Names the design places in `std` that its source does not declare yet: `Vec`, `PointsTo`, `Allocator` and the rest | The compiler knows each one in its module (`PLANNED` in `compiler/crates/resolve/src/names.rs`), with no declaration, and type checking knows nothing of it. Programs import them from where they will be declared. An entry goes when the source declares the name | Write every declaration now, which needs the answers of `std-library-gaps`; or keep them usable with no import until they are written, so that programs written now break when they move |
| Modules for names `design/standard-library.md` does not place | `swap`, `replace`, `as_bytes`, `as_cells` and the rest of `mem.trusted` (`Range`, `Cell`, `range_at`, `move_range`, `offset`, `cast`, `with_cell`) in `std::mem`; `Alive` and `Dead` in `std::lifetime`; `False` and the equality lemmas `sym`, `trans`, `congr`, `subst` in `std::logical`; `Token` and `Resource` in a new module `std::perm` | Other modules. `Token` and `Resource` could go in `std::logical`, beside `Prop` |

## A cost to know of

`std` is resolved and type checked with every compile, about a thousand
lines of declarations. Counted with a program of one empty function, that
is about 3.9 million instructions of name resolution, 2.0 million of type
checking and 0.2 million of elaboration, whatever the size of the program:
on the measured package of 20 copies of the litmus programs, about 4% of
resolution and of type checking. A compiled signature of `std`, as
`mod.signature` describes, would make it a cost paid once; nothing reads or
writes a signature yet.

## Log

### 2026-11-30, the compiler reads the prelude from `std`

Raised with the change that made the compiler read `std`. The owner asked
that open questions be recorded and answered later; each choice is
implemented as in the table until then.

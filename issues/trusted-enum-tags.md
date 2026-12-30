# Trust the tag of an enum that cannot come from C

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Labels:** lowering, llvm, perf

## Goal

In a release build a `match` first compares the tag with the number of variants
and aborts if it is too large. Checked code cannot make such a tag, so
for most enums the comparison is wasted. It also keeps LLVM from simplifying a
`match`. For an enum that foreign code can hand to the program it stays.

## Approach

The decision is made for each enum type, from what the runtime IR knows:

| Enum | Who can write its tag | In a `match` |
|---|---|---|
| An `extern enum` (`Enum::tag` is set, or its linkage is not internal) | C, in an argument, a result, a field, or memory that it was lent | Checked, as today |
| Any other | Only checked code | Trusted |

- **Trusted:** the arm for no variant is LLVM's `unreachable`, without a branch
  in front.
- **Checked:** the code is the same as now, wherever the value came from. A
  check only where a value enters would miss what C writes later to memory
  that it was lent.

An `Option` or a `Result` that crosses to C is converted to a struct at the call
and never comes back as one (`foreign.result`), so the type that a `match` sees is
an ordinary enum. `foreign.caller` already makes C promise that a tag names a
variant and asks for no check, so keeping one changes no rule.

If a new way to make a value from foreign bytes is added, the table needs a new
look. At the time of writing these are RFC 0111 (`repr` and transmute), RFC 0187
(reinterpretation) and RFC 0211 (enums without a tag of their own).
In doubt an enum is checked.

## Required behavior

- Only LLVM release builds change. Development builds, Cranelift and C keep the
  check for every enum.
- One function decides whether an enum is trusted, with the table above in its
  comment.
- An enum stored as a pointer, or without a tag, is read as today.
- The backend's README no longer says that every bad tag aborts.

## Out of scope

A `bool` or a `char` from C. Release builds already trust the first to be 0 or 1.

## How it is verified

- A C caller passes an `extern enum` with a bad tag in each way that the compiler
  supports: by value, in a struct, behind `&`, in a slice, and written through
  `&mut` during a callback. Each aborts, in development and in release. If the
  compiler refuses one of these forms, the pull request lists it.
- An `extern enum` inside an ordinary one, such as `Option<Color>`, is still
  checked when the inner value is matched.
- A test on the emitted LLVM IR: a `match` on an ordinary enum has no abort, and
  one on an `extern enum` has.
- With the decision turned around, these tests fail.
- `cargo xtask diff-run` and `--fuzz 2000`; the instructions of all programs in
  `source-runs` before and after.

## Log

### 2026-12-30, comparison with Rust 1.101

Of 70 programs from `source-runs`, six changed, and the total fell from 5,602 to
5,336 instructions. All 70 gave the same exit code. The owner asked for checks to
stay where a tag's source is less clear, such as a value from C.

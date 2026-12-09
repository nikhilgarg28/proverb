# Witness-table dictionaries in chapter 13 erasure

- **Kind:** design
- **Status:** open
- **Blocks:** development-build compilation of generic functions
- **Rules:** `gen.compile`, `elab.dictionary`, `elab.specialize`, `core.ctx.drop`, `core.check.intrinsic`

## Scope

The owner chose witness tables ([chapter13-dictionary-shape](chapter13-dictionary-shape.md)).
This is the plan for building them, with the questions it must answer
before code. Release builds keep specializing; both profiles share the
chapter 13 erasure up to the point where a generic function is compiled.

## Plan

1. **One shared body per generic function.** A runtime function with type
   parameters compiles once. Its shared body takes every value whose type
   mentions a type parameter by pointer, and takes one witness per type
   parameter and one member table per bound, as extra leading parameters.
2. **The instance keeps the specialized ABI.** `f<i32>` is still a
   function with `f<i32>`'s concrete signature (`gen.compile`: same ABI).
   It is a small adapter: it stores its by-value arguments in typed slots,
   passes their addresses and the constant witnesses for `i32` to the
   shared body, and returns the result slot by value. A function address
   of `f<i32>` is the adapter's (`fn.pointer.from`).
3. **A value witness is a size and an alignment.** Moves and copies of a
   value of parameter type are copies of that many bytes (`core.dyn.steps`:
   a move reads storage). Drop is not in the value witness: by
   `core.ctx.drop` it is the member of the parameter's class, so it is in
   that bound's member table.
4. **A member table holds one entry per runtime member of the trait**,
   plus the value witnesses of the trait's associated types. An entry is
   the address of a shared-ABI thunk of the impl's member: values whose
   type mentions a parameter are passed by pointer, as in the shared body.
5. **Layout at run time.** A local of a type that mentions a parameter
   gets a stack slot sized from witnesses when the shared body starts (all
   slots are made on entry, so a loop does not grow the stack). The offset
   of a field of `Pair<T>` or of a payload of `Option<T>` is computed from
   the witnesses by the same layout rule the backends use for concrete
   types, so a pointer to a concrete `Pair<i32>` and the shared body agree.
   A witness for a compound argument (`g<Pair<T>>` called from `f<T>`) is
   built at run time from its parts.
6. **New IR forms.** A stack slot of a run-time size and alignment; a
   pointer plus a byte offset; a copy of a run-time number of bytes; a
   layout value (the offsets, size and alignment of a struct or enum
   shape given its fields' witnesses); and, as constants, the size and
   alignment of a concrete IR type. These stay symbolic in the IR, so the
   Lean and Rust erasures produce the same IR, and each backend (and the
   Lean IR interpreter, which counts cells, not bytes) gives them values.
7. **Statics.** Witnesses and member tables of concrete types are constant
   statics; an IR static's initializer may then hold function addresses
   and the symbolic size and alignment constants.
8. **Models and tests.** The Lean erasure model emits the same shared
   bodies and adapters; `lean-compare erase` compares them, and
   `diff-run --core` runs every generic program in both profiles on Lean
   and all three backends.

## Questions

- **W1.** Development builds pass witnesses even for parameters only used
  behind a pointer (`&T`, `Ptr<T>`), where no size is needed.
  Recommended: pass them anyway, one uniform calling convention.
- **W2.** A generic function called only at one instance in the program
  could be specialized in development builds too. Recommended: no; one
  rule per profile, so development builds test the dictionary path.
- **W3.** A shared body's locals of parameter type: one slot each (simple,
  more stack) or slots reused across disjoint lifetimes. Recommended: one
  each for now.

## Log

### 2026-12-09, PR #132
Written by the erasure thread after the owner chose witness tables.

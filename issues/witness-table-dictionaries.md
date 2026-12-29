# Witness-table dictionaries in chapter 13 erasure

- **Kind:** design
- **Status:** open
- **Blocks:** development-build compilation of generic functions
- **Rules:** `gen.compile`, `elab.dictionary`, `elab.specialize`, `core.ctx.drop`, `core.check.intrinsic`

## Scope

The owner chose witness tables ([chapter13-dictionary-shape](chapter13-dictionary-shape.md)).
This is the plan for building them, with the questions it must answer
before code.

Whether an instance is compiled through the shared body or specialized is
a policy that erasure asks once per instance (generic function and type
arguments), not a property of the build: the build profile does not pick
it. The policy is a value, `Specialization`, passed to erasure (P1,
decided below); changing it never changes the shared bodies or the
adapters.

## Plan

1. **One shared body per generic function.** A runtime function with type
   parameters compiles once. Its shared body takes every value whose type
   mentions a type parameter by pointer, and takes one witness per type
   parameter and one member table per bound, as extra leading parameters.
2. **An adapter for the address of an instance.** A call of `f<i32>` calls
   the shared body directly (2026-12-25 below). `f<i32>` is a function with
   its concrete signature (`gen.compile`: same ABI) only where one is
   needed, as for its address.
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
   `diff-run --core` runs every generic program under both policies on
   Lean and all three backends.
9. **The policy.** Erasure takes a function from an instance to
   `Shared` or `Specialized`, by the function alone, so that callers know
   which to call. The adapter of a `Shared` instance and the body of a
   `Specialized` one have the same name and the same concrete ABI, so
   function addresses and the backends never see which was chosen. The
   Lean model takes the same policy as a parameter, and
   `lean-compare erase` runs both of the extreme policies (share every
   instance, specialize every instance).

## Questions

- **W1.** Development builds pass witnesses even for parameters only used
  behind a pointer (`&T`, `Ptr<T>`), where no size is needed.
  Recommended: pass them anyway, one uniform calling convention.
- **W2.** A generic function called only at one instance in the program
  could be specialized in development builds too. Recommended: no; one
  rule per profile, so development builds test the dictionary path.
- **P1.** Which instances go through the shared body. The policy sees
  one instance (function and type arguments) and the frozen program, and
  must be a pure function of them, so erasure stays parallel and
  deterministic. A rule on how many instances a function has does not fit:
  which instances exist depends on the policy itself (a shared body asks
  for no instances at its parameters' types), so it needs a fixed point.
  Options:
  (a) a size rule: specialize an instance when its function's Core body
  is small (at most N statements, N = 24 to start, measured on the
  corpus and benchmarks), share it otherwise. In a small body, witness
  arithmetic and byte copies cost more than the work, and the specialized
  copy is cheap and inlines; a large body is compiled once, which saves
  code size and compile time.
  (b) share every instance; specialize only where the source asks (an
  attribute, through an RFC).
  (c) specialize every instance; share only where the source asks.
  Recommended: (a) now, with a per-function source override as a later
  RFC if measurements call for it.
  Decided: a policy enum passed to erasure with three values: always
  specialize, always share, and (a) with its threshold in the value. The
  driver chooses and passes one later.
- **W3.** A shared body's locals of parameter type: one slot each (simple,
  more stack) or slots reused across disjoint lifetimes. Recommended: one
  each for now.

- **W4. Where the layout rule lives in shared bodies.** Plan step 6 left
  open how a shared body computes offsets and sizes from witnesses.
  (a) Symbolic IR forms (a layout value, a field offset of a shape, a
  slot of a witness's size), which every backend and the Lean IR
  interpreter evaluate: the layout rule is written four times (C,
  Cranelift, LLVM, Lean), and the Lean interpreter keeps counting cells,
  so it cannot catch a byte-offset mistake. (b) Byte-level shared bodies:
  erasure (Rust, with its Lean twin) writes the layout rule once, as
  ordinary IR arithmetic on `usize` over the witnesses, and the backends
  gain only four small forms: a stack slot of a run-time size and
  alignment, a pointer plus a byte count, a copy of a run-time number of
  bytes, and the size and alignment of a concrete IR type as a constant.
  The Lean IR interpreter moves to byte-addressed memory with a Lean twin
  of `native_layout`, so `diff-run --core` checks layouts byte for byte
  against the backends. Recommended: (b); it is one rule instead of four,
  and the model then checks the thing most likely to go wrong. Its cost
  is the interpreter's memory model, a one-time rewrite of `IRRun.lean`.

- **W5. Where a slot of run-time size lives.** A shared body needs stack
  memory whose size is known only from witnesses. C and LLVM have a native
  `alloca`; Cranelift has no stack slot of run-time size (its dynamic
  slots are only for scalable vector types). (a) Native `alloca` in C and
  LLVM and a separate slot stack in Cranelift: fastest in C and LLVM, but
  two mechanisms whose overflow behaviour and fiber handling differ.
  (b) One slot stack per thread for every backend, kept by the runtime: a
  slot is a bump of its top (rounded to the alignment, checked against its
  end, aborting on overflow like a stack overflow), and a shared body
  resets the top on exit. One mechanism and one test of it; with split
  stacks each fiber carries its own. It costs a little speed in
  development builds only, since release builds specialize. Recommended:
  (b).

## Build notes

The order of the build, each step with its Lean twin and tests:

1. Done: the per-instance policy (`erase_with`), byte-addressed Lean IR
   memory with the layout twin, the byte forms (`SizeOf`, `AlignOf`,
   `Offset`, `CopyBytes`), the slot stack (`Slot`, `SlotMark`,
   `SlotRelease`), and a runnable generic corpus (`GenericRunLitmus`).
2. Statics whose initializers hold function addresses, in every backend
   (member tables are such statics).
3. Shared bodies. A type is *dynamic* when it mentions a type parameter.
   A shared body takes, before its own parameters, a size and an alignment
   (`u64`) per type parameter and a member-table pointer per bound; a
   parameter of dynamic type by value comes as a pointer to the caller's
   bytes, and a dynamic result goes through an out-pointer. Each dynamic
   local is a slot made on entry; the sizes, alignments and offsets of the
   dynamic types the body names are computed on entry by the layout rule
   as IR arithmetic. A move or copy of a dynamic value is `CopyBytes`; a
   place under a dynamic root is an `Offset` from the slot, read through a
   typed pointer where the projected type is concrete. A call at dynamic
   type arguments goes to the callee's shared body with the arguments'
   witnesses; a member call through a bound loads the entry from the
   table; `drop<T>` calls the table's drop entry (empty today).
4. Adapters: the instance `f<C>` under the `Shared` policy passes the
   constant witnesses of `C`, the addresses of its member tables, and the
   addresses of its by-value arguments, and returns its result slot.
5. Thunks: a member table entry is a thunk with the shared ABI around the
   implementation's function.
6. `lean-compare erase` and `diff-run --core` run both policies.

## Log

### 2026-12-09, PR #132
Written by the erasure thread after the owner chose witness tables.

### 2026-12-09, owner review
The owner took all three recommendations: W1 (pass witnesses for every
type parameter), W2 (no specializing of single-instance functions in
development builds), and W3 (one slot per local for now; reusing slots is
[stack-slot-reuse](stack-slot-reuse.md)). The owner expects to want freer
mixes of dictionaries and specialization than one rule per profile, so the
choice is built as a per-instance policy (plan step 9), and changing it
later is a change of policy only.

### 2026-12-09, owner decision on W4
The owner chose (b): shared bodies are byte-level, erasure writes the
layout rule once as IR arithmetic over the witnesses, the backends gain
the four small forms, and the Lean IR interpreter moves to byte-addressed
memory with a twin of `native_layout`.

### 2026-12-09, owner decision on W5
The owner took (b): one slot stack per thread for every backend, managed
by emitted code (save the top on entry, bump per slot with an alignment
and overflow check, restore on return). The owner plans a live-data
shadow stack for fibers; the slot stack is built behind those three
operations so it can later be backed by that stack instead of being a
third one.

### 2026-12-09, owner decision on P1
The owner chose a specialization policy value passed to erasure:
`Specialization::{AlwaysSpecialize, AlwaysShare, Threshold(n)}`, where
`Threshold(n)` specializes a generic function whose Core body has at most
`n` statements (every statement form counts one) and shares it otherwise.
The driver is wired to choose and pass it later. Built in erasure and in
the Lean model (`Erase.Specialization`); `lean-compare erase` and
`diff-run --core` run all three, the threshold one at 3 so the corpus has
generic functions on both sides.
For now the driver's default (owner, 06:54Z): dev builds use
`AlwaysShare`, release builds `AlwaysSpecialize`
(`Options::specialization`). The policy stays a value, so the profile is
only its default.

### 2026-12-09, owner decision on drop glue in shared bodies

Point 3 put drop in a bound's member table, but a type parameter with no
bounds that is not `?Discard` can still be dropped (`core.ctx.drop`).
Asked whether a shared body finds a parameter's drop glue in its witness
or in an implicit table of its own. Nikhil chose the witness: a value
witness is size, alignment and a pointer to the type's drop glue, which
does nothing for a type with no cleanup. `drop<T>` in a shared body calls
that pointer.

### 2026-12-09, ql41c5: drop glue for concrete types (for owner review)

Built on the agent's own recommendation under the owner's overnight rule
(reversible; logged for review):

- G1. Drop glue is one IR function per runtime type, `$drop<T>(x: &mut T)`,
  made on demand like any instance. `drop<T>(move p)` at a concrete `T`
  calls it on `p`'s place, or does nothing when `T` has no run-time
  content or is plain. The glue takes a pointer so that the same function
  can be the drop-glue entry of a parameter's witness (the 09:11Z
  decision) without an adapter.
- G2. The glue of a type with a `Drop` implementation is a call of that
  implementation's `drop` and nothing more: by `core.check.drop-def`,
  elaboration ends the fields still whole at each return of `drop`
  itself. The glue of any other struct or tuple calls the glue of each
  field or element that has cleanup, in declaration order; that of an
  enum is a `casePlace` on its tag whose arm calls the glue of each
  payload field that has cleanup.
- G3. An array of a type with cleanup has no glue yet (unsupported), and a
  drop at a type parameter in a shared body still does nothing until the
  witness carries its glue.
- G4. Elaboration rejects a `Drop` implementation for an enum for now:
  Core ends a drop's `self` only whole or open, so a payload cannot be
  moved apart inside `drop`.

The Lean model mirrors it in `Erase.lowerGlue`/`glueBody` and in the Core
run (`Run.dropAt` runs the `drop` function or ends the parts). Two generic
runs cover a struct whose field implements `Drop` and an enum whose payload
does.

### 2026-12-09, ql41c5: drop glue in shared bodies, open question

The 09:11Z decision puts a drop-glue pointer beside a parameter's size and
alignment. That serves a type parameter itself, but not a type argument
built from one: in a shared `nest<T>`, the call `id::<GPair<T>>(..)` must
pass a witness for `GPair<T>`, whose glue drops two `T`s and so needs
`T`'s glue, which no fixed function has. Options put to the owner:

- R1 (recommended). A witness is a pointer to a type record
  `{ size: u64, align: u64, drop: fn(*Record, *u8), args: [*Record; n] }`.
  A concrete type's record is a static whose `drop` is its glue (ignoring
  the record argument) or a shared no-op. A compound type built from
  parameters gets a record made in the frame on entry, beside the layouts
  computed there: its size and alignment from that layout, `args` the
  records of its type arguments, and `drop` a shared glue per type
  constructor that reads its argument records and drops the fields at the
  offsets they give. A size or alignment read becomes a load, done once on
  entry. Member tables hold a record pointer per associated type.
- R2. Keep `(size, align, drop)` for parameters, and pass `(drop, env)` for
  a compound dynamic type, `env` holding its parameters' witnesses: two
  witness shapes.
- R3. Leave a generic call at a compound dynamic type argument with
  possible cleanup unsupported in shared bodies.

### 2026-12-09, ql41c5: R1 built (for owner review)

The R1 card had no answer yet, so under the overnight rule the
recommended option is built (9b44cdc1 for the record ABI, then drops
through it). Rust and Lean agree: lean-compare 211 programs under three
policies, diff-run 176 programs on every backend, 0 disagreements. Calls
made while building it, each easy to change:

- R1a. Record layout: `{ size: u64, align: u64, drop: fn(*u8, *u8), args:
  [*u8; n] }`, pointers passed as byte pointers. A shared body takes one
  record pointer per type parameter, before its bound tables, and loads
  size and alignment from it once on entry.
- R1b. A concrete type's record is a static `record for T` whose drop entry
  is `$drop.record<T>` (a thunk calling `T`'s concrete glue) or the shared
  `$drop.none` when `T` has no cleanup.
- R1c. A dynamic compound type gets a record built in the frame on entry.
  Its drop entry is `$drop.none` when the type is plain even with its
  parameters unknown, else the shared glue of its constructor,
  `$drop.shared<GPair>` (`<tuple n>` for a tuple). That glue reads its
  parameters' records from `args`, computes the layout, and calls the
  `Drop` implementation's function through its shared body, or else ends
  each field that may have cleanup (dynamic fields through their record,
  concrete fields through concrete glue), or for an enum the fields of the
  variant its tag names.
- R1d. Associated types: a member table holds `size, align, drop` per
  associated type (it held `size, align`); the record of an associated type
  in a shared body is made in the frame from those three.
- R1e. Not supported yet: a `Drop` implementation whose type parameters
  have bounds, reached through a shared glue (the record carries no member
  tables); arrays with cleanup (as G3).
- R1f. Erasure's plainness test in a shared body treats every type
  parameter as possibly not plain, so a `T: Copy` parameter's compound
  types still get shared glue that ends up calling `$drop.none`. That is
  correct but does work it need not; passing the signature's parameters as
  the class scope would skip it.
- Also added: building a tuple of a dynamic type in a shared body
  (`(x, 5)`), which the fixtures needed.

Fixtures: four `generic runs, .. dropped in a generic body` programs
(GenericRunLitmus.lean). The `Drop` functions in the corpus do nothing
observable, so the runs check that drops are reached and well formed, not
that they ran. An observable drop needs a fixture whose `drop` writes
through a pointer or aborts.

### 2026-12-09, ql41c5: bounded Drop implementations in shared bodies (for owner review)

- R1g. `core.check.drop-def` now also requires the `drop` function's type
  parameters to carry exactly the bounds the type declares, as Rust's
  `Drop` rule does (spec ch13 sentence added; Rust and Lean kernels; new
  message "its drop does not take the type's own type parameters, with the
  bounds the type declares"). Six `drop definitions, ..` kernel litmus
  cases. Reversible: if a `Drop` impl should be allowed fewer bounds, the
  check becomes "a subset" and the glue passes only those tables.
- R1h. A record made in a shared body for `Name<A..>` holds, after the
  records of its arguments, the member tables of the bounds `Name`
  declares on each parameter (closure order, as a shared body takes them).
  The shared glue loads them and passes them to the `drop` function's
  shared body, and they are also there for parts whose types are the
  bound's associated types. Concrete argument: its static table; type
  parameter: the caller's table. A bound at a compound dynamic argument is
  still unsupported (as for calls).
- Fixture: `generic runs, a generic struct whose Drop implementation is
  bounded, dropped in a generic body` (its `drop` calls `Val::val`).
- G3 done (concrete arrays): the glue of `[T; n]` with `T` having cleanup
  is a loop over a `u64` index calling `T`'s glue on each element, first
  to last (Rust `glue_body`, Lean `glueBody`; the Lean Core run's `dropAt`
  ends each element too). The index step is a proved add (`i < n`).
  Fixture `generic runs, an array of a type that implements Drop, dropped
  here and in a generic body` (also through a concrete type's record).
  Still unsupported: an array of a dynamic type in a shared body, which
  needs dynamic array layouts first.
- 2026-12-09 16:44Z: the owner chose R1 (type records, like Swift's
  value witness tables) on the drop-glue card. R1a-R1h stand.
- R1i (bug fix). A shared call at type arguments of which only some are
  dynamic (`second::<T, u32>(x, 5)` in a shared body) passed the concrete
  argument by value, while the callee's shared body takes every parameter
  whose declared type is generic by address. The caller now follows the
  declared types: a concrete argument is spilled to a temporary and passed
  by address, and a concrete result of a generic declared type is written
  through the address of a temporary. Fixture `generic runs, a shared call
  at type arguments only some of which are dynamic` (it failed IR
  validation on every backend before).
- R1j. Generic trait members through a bound in a shared body (`fn
  step<U>(&self, x: U)` called as `s.step::<V>(..)` with `S: Step`). A
  member table entry for a generic member takes the member's own type
  parameters as a shared body does: their records, then their bounds'
  tables, then the parameters (declared-generic ones by address), then an
  out address for a declared-generic result. The entry ("thunk") is itself
  a small shared body: it calls the implementation's function through its
  shared body at the implementation's arguments and those parameters. The
  caller passes records and tables for the member's type arguments (a
  concrete argument's static record and table) and follows the declared
  types for arguments and result (R1i). Fixture `generic runs, generic
  trait members called through a bound`; the pipeline's
  litmus/gen-recursion/member-argument-same.accept.prvb now erases and
  runs. Generic members are never specialized through tables; under
  AlwaysSpecialize no table is used at all.
- The pipeline corpus (`cargo xtask pipeline`) now writes each program with
  its holes filled, so `diff-run --core --corpus target/pipeline-corpus`
  runs them: 18 source programs, 0 disagreements.

### 2026-12-25, owner decision on wrappers

Asked whether to stop generating a wrapper for every type a generic
function is used at: in a development build of the iterator tests, 67,000
of 94,000 functions were adapters and thunks. Nikhil chose one wrapper per
function: development builds call the shared code directly, and trait tables
carry their type arguments. This replaces points 2 and 9 of the plan. It is
built in two steps:

1. Done: a call at concrete type arguments, a hold, a thunk and drop glue
   call the shared body themselves, by the same code as a call in a shared
   body. A lent tuple whose places lie apart is copied into one tuple for the
   call, and copied back when lent `&mut`.
2. Done: a member table carries the type arguments of its implementation, and
   an entry takes the table, so that one entry serves every type. Two more
   words of a table lead to blocks of addresses: the records of the type
   arguments, then the member tables of their bounds, in the order in which
   shared bodies take them. One block is for the implementation's own
   functions, the other for the trait's defaults, which take the receiver and
   the trait's arguments. A word that no entry needs leads back to the table.
   A default that asks more of its receiver than the trait does, and an
   implementation whose function is specialized, keep an entry per type.

A program that does nothing but call small functions through nested tables
runs about 15% slower than with an entry per type, since each entry now reads
its type arguments (measured on 20 million such calls, x86-64).

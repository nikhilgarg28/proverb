# Build operators as declared functions

- **Kind:** task
- **Status:** open
- **Rules:** `ops.declared`, `ops.declared.value`, `ops.declared.proof`, `ops.declared.scope`, `ops.result-facts`, `core.check.prim`, `core.check.prim.gives`

## Goal

[RFC 0164](../design/rfcs/0164-declared-operators.md): every built-in operator on integers,
`bool` and `char` is a function that foundation declares, with what it owes in `needs` and what
it tells in `gives`. The elaborator's own copies of these are gone.

The owner gives this build to Codex. It starts when the owner has accepted the RFC. Nothing of it
is written. Read the RFC, then [chapter 164](../spec/164-proposed-declared-operators.md), which has
the exact rules, then the notes below.

## Steps

Each step is one pull request that leaves main green. A step that changes `compiler/` or `lean/`
is a Build pull request and touches no rule. No step but 4 may change what programs are accepted, and
step 4 only adds some. "Work" is a count of instructions (see [Measuring](#measuring)).

| Step | What | It is done when |
|---|---|---|
| 1. Benchmarks | A row `ops` in `cargo xtask bench` and `bench-gate`: a package with the operators in the groups listed below. The script that compares verdicts. Driver tests of the five packages in `litmus-packages/ops-declared` that have their verdict on main already: those that name no declaration, but for `shift-by-a-variable`. The baseline goes into this issue's log | Two runs of the row count the same to 0.1%. The gate fails on a change that makes `&` cost twice as much (tried, and not merged) |
| 2. Lean model and Core | `core.check.prim.gives`, in the Lean model first: an operation's declaration may have `gives` and then a body of the one form. A call runs the operation, in `Run`, in erasure and in every backend. No declaration uses it yet | The Lean model and Rust agree on new core programs in `litmus-chapter13`: the good form, and one bad program for each part of the rule (a loop, another operation, operands swapped, two operations, a run-time statement between, an assumption, `gives` with no body, a body with no `gives`). Memory operations, which have `gives` and no body, still pass. The model's `Run` and the backends agree on the good one (`diff-run`), and `diff-run --fuzz` rejects the mutants |
| 3. Declarations | `foundation/prim.template` and the file that `cargo xtask std` writes from it. The elaborator takes a body in a declaration, proves the first entry as a theorem, and checks that it says what the result is. A call by name works. The module is made for each pointer width, as `combined_primitives` makes `std::prim`. New language items: the lemmas `nat.div_le`, `nat.mod_lt`, `nat.land_le_left` and `nat.land_le_right`, conversions that are exact or proved, `bool` and `char`, and shifts by both operand types. Operators don't use them yet | A test goes through every operator and type that the typer accepts and finds exactly one declaration, and none is left over. The cases in `litmus-packages/ops-declared` that are about declarations have their verdicts. Five of them replace foundation, which `proverb check` can't do, so they need a test that elaborates the example's foundation as std's own. `u64 as usize` and `usize as u32` owe a proof on 32 and on 64 bits only, as today. `cargo xtask diff-library` passes. An empty program takes at most 1.5 ms longer, and std's stored file grows by at most 3% |
| 4. `&`, `/`, `%`, `>>` | These four use their declarations. `operation` and `operation_result` in `from_typed.rs` and `of_operation` and `of_and` in `quotient.rs` are deleted. The unsigned `>>` gives `r <= a`. `ops.result-facts` is built as revised | Checking `&` takes at least 60% less work, `/` and `%` by a variable at least 25% less, and every other group at most 2% more. `shift-by-a-variable` passes, and every program has the verdict it had, but for those that needed the new fact |
| 5. `+`, `-`, `*`, `<<`, unary `-` | These use theirs. `width_proof` keeps its work | Each of these groups takes at most 2% more work. The errors for a missing proof have the same text |
| 6. The rest | `\|`, `^`, `!`, comparisons, `as`, the operators on `bool` and `char`, and literal patterns. `prim_sig`, `prim_op`, `convert_sig` and `Body.prims` are deleted, but for the float bit casts that `convert_sig` builds, and `intrinsic_sig` serves the bodies of declarations and division by a numeral only | `proverb elab --core` of a user's program has no operation of the elaborator's own in it, such as `$and.wrapping.u32.u32`, but for `/`, `%` and `>>` by a numeral (see the notes). Each group takes at most 2% more work. |
| 7. Std's methods | The methods of `std::prim` that are one operation keep their mark in the core, so dev builds run them in place. First comes [the bug with large arrays](operators-on-elements-of-large-arrays.md) | The run-time loop below takes at most 65% of its time on main in a dev build, with Cranelift and with C, and no more than on main in release. `large-array-slices.prvb` passes |
| 8. Texts | Chapter 164 moves into chapters 6 and 13, this issue closes | `cargo xtask check` and `pr-check` pass |

2 can be written beside 1. Every other step needs the one before it, except that 7 needs only 3 and
the array bug. If a step misses a limit, profile it once before the next one starts. If it still misses,
stop and ask the owner. Up to step 6 a stop leaves some operators declared and some not, which works.

## Measuring

**What is compared.** Each pull request against the commit of main that it contains, and the last one
also against the commit that merged step 1 (`bench-gate --base <commit>`). Both are built in release mode
from the repository, on the same machine. Never against the numbers in the RFC, which are from another machine.

**Work decides, time is reported.** On the cloud machines the time of one program moves by a fifth
from run to run, and an instruction count doesn't move. So each limit is on a count, but for those of running
programs. Report the time as well: the median of 9 runs, with the two compilers taking turns.

**Where the limits come from.** For `&`, `/` and `%` they are from times in the trial (81%, 31% and 39% less), with room.
Of instructions, only the `elab` half could be counted in the trial, over the empty functions:

| 1,000 operations | Main | Trial |
|---|---|---|
| `&` | 54.5 million | 14.6 million |
| `%` by a variable | 68.4 million | 31.7 million |
| `+` | 38.4 million | 38.2 million |
| `-` | 30.8 million | 31.3 million |

The `fill` half on main is 211 million for `&`, 195 for `%`, 182 for `+` and 104 for `-`. If the first counts of steps
4 and 5 show that a limit can't be right, say so in the log and ask the owner for another. `bench-gate` fails above 5%, or above
its `--limit`, which holds for all rows. The smaller limits here are read off its table.

**The row `ops`.** One package for each group, with 100 functions of 10 operations each, and one of
the same functions without an operation. The row is the difference of the two, so that std's loading and the
functions themselves don't hide it. The groups are `+`, `-`, `*` with proofs from `needs`; `&`; `^`; `/` and `%` by a
variable; `/` and `%` by a numeral; `<`; `<<` and `>>` by a numeral and by a variable; `as` both ways; `wrapping_add`.
Each once with independent operations and once with each using the last one's result. `gen.py` in
[the spike](../spikes/declared-operators/README.md) writes such programs. Count both stages that the gate has for source programs: `elab`, which writes the core
program, and `fill`, which searches the proofs and checks everything in the core. Report them apart, and hold the
limit against their sum, since this work moves from one to the other.

| What | How | Limit, over the whole build |
|---|---|---|
| Each group of operators | `cargo xtask bench-gate --base origin/main`, row `ops` | `&` at least 60% less, `/` and `%` by a variable at least 25% less, every other group at most 2% more |
| Ordinary code | The gate's rows `elab`, `fill`, `package`, `types`, `small`, `long`. And `chapter13-check` of the LevelDB port in the spike, with `proverb check --timings` | At most 1% more in each row. No difference in the port's time |
| Checking std | The gate's row `std/line`, also multiplied by std's lines, since the new declarations are cheap ones, and the time of `proverb std build` with an empty `PROVERB_SYSROOT` | At most 2% more, in both |
| Starting up | An empty program, 40 runs each, in turns. The size of `std-64-le.core` | At most 1.5 ms and 3% more. The trial, with 330 of about 480 declarations, had 0.8 ms and 1.8% |
| Many facts | The examples with 70 sums and with 40 quotients of one variable. And how many `&` with different masks of one variable go before a proof about it fails: 31 on main at 39f0b68dd | The examples pass. The number is not lower |
| Editing | [The incremental suite](../perf/README.md#incremental-regression-suite). After an edit of one function's body in the port, see which functions are checked again | The same functions as on main |
| Dev code | `run_time_loop.prvb` in the spike, `build` with each backend and `run`, median of 5 | Step 7's |
| Release code | The same with `--profile release`, and `cargo xtask bench-backends` | At most 2% slower. The machine code of the loop is the same as before with LLVM |

**Verdicts.** For every program in `litmus/` and `compiler/crates/testkit/tests/source-runs/`, compare the exit code and
the errors, text and place, of both compilers. The spike's `verdicts.py` does it in about two minutes on four cores. Any
difference goes into the pull request with its reason. A timeout is a difference too.

**What to write down.** Each pull request has the table for its groups, before and after, with the commit
of both, the machine, and the commands. `cargo xtask bench --record` adds the line to `perf/log.jsonl`. The last
one has the whole table against the baseline of step 1.

## Notes

### What is decided, and what is open

If the owner accepts the RFC, what it and chapter 164 say is decided. The steps, their order and
their limits are a plan, and can change with a reason in the log.

### Where things are

Names are those of main at 39f0b68dd.

| What | Where |
|---|---|
| Which operation an operator is | `prim_op`, `prim_sig`, `convert_sig` and `intrinsic_sig` in `compiler/crates/elab/src/from_typed.rs` |
| The use of an operator | `Body::primitive` there. It is reached from `K::Prim`, `K::Cast` and `K::CompoundAssign`. A literal pattern builds its own call, at `Split::Test` |
| The facts at each use | `Body::operation` and `operation_result`, and `of_operation` and `of_and` in `from_typed/quotient.rs`. The rest of that file serves the search and stays |
| Declarations without a body today | `intrinsic_of_lang_item`, `intrinsic_body` and `prim_call_body`. `intrinsic_body` takes the mark off, which is why `wrapping_add` is a call in dev builds. The signature code refuses "a primitive operation with a body" |
| The rule in Core | `primitive_ok`, `intrinsic_ok` and `prim_bound_ok` in `compiler/crates/core/src/chapter13/check.rs`. `result_ty` defines the result as `prim_value` |
| The rule in Lean | `intrinsicOk` in `lean/Proverb/CoreSpec/Exec.lean`, `primValue` and `primBound` in `Kernel.lean` beside it, and what a call does in `Run.lean` and `Erase.lean` |
| Who takes the mark to mean "no body" | `erase/src/chapter13/body.rs` and `body/shared.rs`, `request.rs`, `live.rs`, `codegen/src/entry.rs`, `core/src/generics/instances/declared.rs`. Search for `intrinsic.is_some()` |
| The template tool | `compiler/xtask/src/stdgen.rs` |

### What is easy to get wrong

- **The form of a body is a matter of soundness.** `loop {}` as a body proves any `gives`, and the
  machine runs the instruction and returns. The check has to compare the whole body, in Core and in Lean,
  and not only find the operation in it.
- **There are two powers of two.** The core states shifts with the prelude's `pow2`. Foundation's
  `pow2(n)` is `pow(2, n)`, and the two are equal by a lemma and not by evaluation, unless `n` is
  a numeral. So the core refuses `a * pow2(b) < pow2(32)` as what `<<` needs, and takes
  `a << b < pow2(32)`. And the lemma for `a >> b <= a` has to be about the core's `pow2`, which the
  language item `pow2` names.
- **Keep the core's own words for what is owed.** The trial put what the declaration `needs` into the core's
  signature, and the port took 12% longer to check. It now checks that both are the same by evaluation, and
  puts `prim_bound`'s form there. Then there is no difference.
- **Write `pow2(32)` in `needs`, never `pow(2, 32)`.** With `pow`, a caller's proof takes twice as long.
- **Foundation can't use std.** `u32::MAX` is std's, so the template writes the number. `usize::BITS` is there.
  The width of `usize` is not known when foundation is written, and std is built for 32 and 64 bits.
- **`/`, `%` and `>>` by a numeral.** A call in the core binds everything that its declaration gives, and the search
  takes its facts from the core program. So a call of the declaration would put the fact in scope. Run the
  bare operation instead, the one that the declaration's own body runs: it owes the same and gives
  nothing. The trial does this, and it needs nothing new in the core.
- **Memory operations are primitive too.** `mem.take` and others have `gives`, no body and a trust reason. The new rule
  isn't about them.
- **An obligation can depend on the target.** `x as usize` from `u64` owes a proof on 32 bits and nothing on 64, and the
  core refuses a proved operation that owes nothing.
- **A call by name was never made to work.** The trial's checker refuses it (P0907), since the first entry isn't in
  the core's `gives` and the call still binds it. Elaboration has to pass the theorem instead.
- **Two functions have the language item `intrinsic.shr.wrapping.u32`** once `>>` is declared, because std's
  `wrapping_shr` has it already. Look operators up by a table made from foundation's module, or give them items
  of their own.
- **`x.wrapping_add(y)` is called by name,** so its one entry must still be nameable and in scope after the call,
  while the result becomes defined. Search meets the same fact in two ways then. Compare the verdicts with care in step 7.
- **Contracts are not operators that run.** `gives(@(r === a / b))` gives no `r <= a`. A test has it.
- **`proverb` crashes under valgrind** (3.22), and its release build has no symbols. Count with `xtask`, which has
  neither problem and is what the gate uses. The package is a folder with
  a `main.prvb`, and `xtask` has to run inside the repository. One count takes one to three minutes:

  ```
  cargo build --release --package xtask
  valgrind --tool=callgrind --callgrind-out-file=/dev/null '--toggle-collect=*bench*measured*' \
      target/release/xtask bench-one <package> elab 1 once
  ```

  **`fill` stops as soon as operators are calls**, with "core.check.call: no such function", since `one_elab` gives the
  core only the package's own functions. This breaks the gate's own `fill` row too. Step 1 has to add the functions of
  std and foundation that the program calls, as the driver does. Look at the output and not only at the count: a run
  that failed has a count as well.

  For `fill`, the toggle is `*bench*measured_fill*`. The number after `Collected :` is the count.

### What was tried

[The spike](../spikes/declared-operators/README.md) has the trial as a patch, the programs and the scripts. The numbers are in the RFC. It
answers whether the design works and what it costs. It is no start of the build: it has the check of a body's
form nowhere, drops the first entry without checking it, reads options from the environment, and has no Lean side.

### Other work in the same files

- RFC 0159 (generic code at `Heap`, [PR 861](https://github.com/nikhilgarg28/proverb/pull/861)), also for Codex, changes the core's signatures and the file format. It
  touches few of the same functions, but whoever comes second has conflicts in `check.rs` and `Kernel.lean`.
- PR 625 (the daemon) changes how a compile starts, so measure starting up again after it.

## Out of scope

- Facts that no operator gives today, such as bounds of `|` or `^`. After this build each is a line in the
  template, and a question to the owner.
- `let r # (value, bounds) = x & y;`, naming what an operator gives without calling its declaration.
- What `linear` counts as a fact, and operators on floats.
- The checked operators, `a.add<Asserted>(b)`.

## Log

### 2026-12-26, project thread "Move integer operators to intrinsics"

Planned with RFC 0164.

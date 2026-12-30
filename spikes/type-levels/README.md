# What do definitions with levels cost, and does std pass with them?

**Question.** [RFC 0159](../../design/rfcs/0159-type-levels.md) lets a definition
take types of any level. What does that cost the kernel, which of std's
definitions can have it, and does Lean's kernel accept the result?

**Tried.** A trial version of the Rust kernel, and a program that puts levels into
std's checked definitions after the fact. Elaboration is not touched: the input is
the term file that `cargo xtask diff-library` writes.

- `trial-kernel.patch`, on commit `d06137483`, the head of PR 843 at the time. It adds
  `proof_kernel/levels.rs` (the levels), `proof_kernel/lift.rs` (puts levels into std),
  and `examples/levels.rs` (runs and measures).
- `nodes.py` turns the term file into text for the trial.
- `count.sh` counts the kernel's instructions.
- `Lifted.lean` gives the result to Lean's kernel.

**Answer.** Std passes, no proof changes, and the kernel runs 4% more instructions
without levels in std and 7% more with them.

| With the RFC's rule (`RULE=1`) | |
|---|---|
| Types with a type parameter that takes any type | 163 of 209 (338 types in all) |
| Definitions with one | 754 |
| Terms, 857,651 without levels | 869,246 |
| Different lists of levels, 9 without | 205 |
| Instructions, 7.81 billion on `d06137483` itself | 8.11 billion without levels in std, 8.34 with |
| Median time, 2.73 s on `d06137483` itself | 2.69 s and 2.72 s, where runs differ by 3% |
| Lean's kernel | accepts all 338 types and 3,940 definitions; of 11,143 judgements it refuses 0 and doesn't finish 61, as without levels |

Twelve definitions stayed ordinary although the rule names them: eleven of the
derived `DecidableEq` of `List`, `Option` and `Result`, whose `match` has arms of
different levels, and `pack_record`, which makes a `Rec`.

Without `RULE=1` the program tries which parameters *can* take any type. 1,129 of the
1,262 definitions with type parameters can for all of theirs, and 103 more for all
but one.

## Running it again

The term file has to be in the layout from before PR 841, so it comes from an
older commit than the trial. All of this needs Lean 4.36.0 and a stack without a limit
(`ulimit -s unlimited`). `$here` is the path of this folder.

```sh
# 1. the term file, with main at 1f3a997b2
cd lean && lake build proof-library && cd ..
cargo xtask diff-library                    # writes compiler/target/proof-library/std.{terms,json}
mkdir /tmp/in && python3 $here/nodes.py compiler/target/proof-library /tmp/in

# 2. the trial, in another checkout
git fetch origin refs/pull/843/head && git checkout d06137483
git apply $here/trial-kernel.patch
cd compiler && cargo build --release -p proverb-core --example levels
RULE=1 target/release/examples/levels /tmp/in            # counts, then times, about a minute
RULE=1 DUMP=/tmp/lifted.txt target/release/examples/levels /tmp/in
$here/count.sh target/release/examples/levels /tmp/in lifted   # or plain; needs valgrind

# 3. Lean's verdict, in the checkout of step 1, about 3 minutes
cd lean && lake env lean --run $here/Lifted.lean /tmp/lifted.txt
```

`USE=1` lists what stayed ordinary and why (`FORCED`: a field, a bound or a signature
needs an ordinary type). `WHY=1` prints the kernel's reason for each refusal.

## What not to copy from it

- Levels are in a table of each thread (`thread_local!`). The kernel's work is split
  over threads and its terms are stored, so the real ones have to be lists in the
  store, as the RFC says.
- A declaration's number of level parameters is read off its terms. The real kernel
  gets it from the declaration and refuses a term that names another one.
- `lift.rs` finds levels by checking a finished definition again and seeing what fails. It
  shows that levels exist. Elaboration has to compute them from the declarations.
- `polyFunext` stands beside `funext` and `semanticFunext`. The real `funext` takes the
  levels itself.

One thing is worth keeping. `Needs` holds the number of level parameters in the upper
bits of the number of binders, and `Id::no_levels` answers for leaves without reading
the store. These two brought the cost without levels from 11% to 4%.

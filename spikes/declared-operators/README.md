# A trial of operators as declared functions

It answers whether [RFC 0164](../../design/rfcs/0164-declared-operators.md) works on all of std, what it costs, and which
programs change their verdict. The numbers are in the RFC. It is not the start of [the build](../../issues/declared-operators-build.md).

| File | What |
|---|---|
| `trial.patch` | The trial compiler, on main at 39f0b68dd, with the 330 declarations that `declarations.py` wrote to `foundation/int/mod.prvb` |
| `gen.py` | Writes the benchmark programs: 1,200 functions with 10 operations each, and programs with many facts about one variable |
| `compare.py` | Times `proverb check` of several compilers in turns |
| `verdicts.py` | Compares what two compilers say about every example program |
| `run_time_loop.prvb` | A loop of 400 million rounds with a `wrapping_mul` and a `wrapping_add` |
| `port/` | A part of LevelDB in Proverb, 758 lines, as ordinary code to check |

## Running it

```
git checkout 39f0b68dd
(cd compiler && cargo build --release --bin proverb) && mkdir -p /tmp/main && cp compiler/target/release/proverb /tmp/main/
git apply spikes/declared-operators/trial.patch       # take the spike's files from its own branch
(cd compiler && cargo build --release --bin proverb) && mkdir -p /tmp/trial && cp compiler/target/release/proverb /tmp/trial/
for c in main trial; do mkdir /tmp/$c/std; PROVERB_SYSROOT=/tmp/$c/std /tmp/$c/proverb std build; done

python3 spikes/declared-operators/gen.py /tmp/ops
python3 spikes/declared-operators/compare.py 4 9 main=/tmp/main/proverb,/tmp/main/std trial=/tmp/trial/proverb,/tmp/trial/std -- /tmp/ops/{none,and,xor}.prvb
python3 spikes/declared-operators/verdicts.py /tmp/main/proverb,/tmp/main/std /tmp/trial/proverb,/tmp/trial/std
PROVERB_SYSROOT=/tmp/trial/std /tmp/trial/proverb build -o /tmp/loop spikes/declared-operators/run_time_loop.prvb && time /tmp/loop
```

The first program that `compare.py` runs is slower than the rest, so run one before you measure.
The programs `sums_`, `masks_` and `quotients_` are for their verdict and not for their time. `masks_32` and
the longer ones are refused by both compilers, and `sums_80_call`, with ordinary calls, too.

## What not to copy

- **The core doesn't check the form of a body.** It only lets a primitive operation have one. With this patch
  `loop {}` proves anything.
- The first entry is dropped from an operator's signature, and no code compares it with the core's own value.
  All 330 were checked once, by compiling the same file as ordinary functions.
- The elaborator finds a declaration by its path, `foundation::int::and_u32`, and not by its language item.
- For `/`, `%` and `>>` by a numeral it runs the bare operation, without the declaration.
- It has no conversions, no operators on `bool` and `char`, and no Lean side. `sysroot` prints a line.
- `TRIAL_LIT=1` puts facts in scope after numerals too. Set it for `std build` and `check` to see which programs
  that refuses. `TRIAL_KEEP=1` leaves the declaration's own words for what is owed in the core.

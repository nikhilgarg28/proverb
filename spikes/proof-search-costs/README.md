# What proof search costs

**Question.** What does each step of the search for a hole cost per
obligation, and how does `linear` scale with the facts in scope?

**What was tried.** `gen.py` writes a package of 8 modules × 50 functions in
which every function discharges a fixed number of obligations of one kind:

| Kind | Obligation | Found by |
|---|---|---|
| `base` | none | – |
| `fact` | a call needing `x < 100`, with `x < 100` in scope | a known fact |
| `compute` | `prove(k + 3 * 4 == k + 12)` | `compute` |
| `linear` | a call needing `x + 1 <= 100`, with `x < 100` in scope | `linear` |
| `chain` | the same goal from `x0 < x1 < … < xF < 100` | `linear`, all facts relevant |
| `noise` | the `linear` goal with F unrelated facts `zi < i + 2` in scope | `linear` |
| `noisefact` | the `fact` goal with F unrelated facts in scope | a known fact |
| `conj` | a call needing `x < 100`, with `y < 50 && x < 100` in scope | `linear` |

`run.py` checks each package cold with `proverb check --timings-json` and
reports medians of the stage times.

```sh
python3 run.py <path-to-proverb> /tmp/work results.json 3 \
    base:8:50:10:4 fact:8:50:10:4 compute:8:50:10:4 linear:8:50:10:4 \
    chain:8:50:10:1 chain:8:50:10:8 chain:8:50:10:32 noise:8:50:10:32
```

Measured at `1bbdbd7` with a release build of `proverb`, on a shared
two-vCPU cloud VM, three runs each. The search runs in the core checker, so
the figures come from the `core-check+erase-prepare` stage: its time above
`base`, divided by the 4,000 obligations. They include checking the call as
well as the search.

**Answer.**

| Step | Per obligation |
|---|---|
| Known fact | 1.6 µs |
| `compute` | 1.8 µs |
| `linear`, one fact | 2.7 µs |
| Conjunction fact (through `linear`) | 1.7 µs |

| Facts in scope | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| `chain`: all relevant | 2.3 µs | 2.6 µs | 5.1 µs | 9.1 µs | 25 µs | 95 µs |
| `noise`: one relevant, the rest unrelated | 2.3 µs (none) | – | – | 6.6 µs | – | 68 µs |

With 32 unrelated facts and a goal that is a known fact, an obligation cost
about 8 µs, nearly all of it bringing the facts into scope once per
function. `linear` is given every fact in scope and solves the system again
for each obligation, so its cost grows with the facts in scope whether or
not they are relevant. [RFC 0014](../../design/rfcs/0014-compile-time-language.md)
uses these figures.

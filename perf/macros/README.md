# Macro benchmark

`gen.py N macro` writes a package of `N` functions, each with five macro uses: three the summary speaks for (`halve!`, `below!`, `both!`) and two that go to expansion (`run!`, whose argument is `()`, and `twice!`, which places an argument that names a local twice). `gen.py N plain` writes the same functions with the code written out. Time both with `proverb check app --timings`; `expand-macros` is the part of `resolve` that expands.

Measured 2026-12-03, N = 10,000, release build, one machine, minimum of five runs (ms):

| stage | plain | macro |
|---|---:|---:|
| parse | 63 | 47 |
| resolve (with expansion) | 27 | 153 |
| expand-macros | 4 | 133 |
| typecheck | 72 | 68 |
| elaborate | 373 | 485 |
| core-check | 95 | 138 |
| total | 851 | 1333 |

Type checking does not grow: uses the summary speaks for are checked as calls, and the templates once. Expansion costs about 2.7 µs a use, most of it parsing the expanded file again; elaboration and the core checker see the code of every use.

## Macros with ordinary code

`gen.py N code` adds to each function a use of `scaled!`, a macro whose body is ordinary code (a helper call and a branch choosing the template). Measured 2026-12-04, N = 2,000, release build, `proverb resolve`, callgrind instructions (wall time on the machine was too noisy to compare):

| | macro | code |
|---|---:|---:|
| program | 405M | 621M |
| expansion | 204M | 401M |
| checking the code package, once | | 58M |
| evaluating the 2,000 uses | | 49M (25k a use) |

Two fixes found here: the code package's readiness test scanned the whole tree for each item (quadratic: 4.4G instructions at N = 2,000), and a thread per evaluation cost about 40 µs a use in handing over; expansion now runs on one thread with a deep stack and evaluates where it expands. A use's template is read once per distinct text. The evaluator's own cost per use (strings cloned for names, labels and recorded reads) is the next thing to cut.

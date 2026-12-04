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

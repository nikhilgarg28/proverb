# Reproducing the measurements

Use a clean checkout at `6d6be524e631f6730447cf4b2262ba8bb2a2072d` and the scripts in this directory. Measurements were made on Linux x86-64, four CPUs of quota, rustc 1.100.1 and GCC 14.2. The Rust compiler builds an optimized Proverb CLI. The CLI compiles Proverb in the default dev profile. The tests use the stock host linker configuration. No Jitter integration or compiler patch was used.

Run from the directory containing these scripts with ROOT set to the checkout.

```sh
(cd "$ROOT/compiler" && cargo build --release --locked -p proverb-driver)
out="$ROOT/compiler/target/release"
python3 ../../examples/proverb_test_probe.py "$out/proverb" > admission.log
SIZES=100 REPS=1 python3 measure.py "$out/proverb" > smoke.jsonl
python3 measure.py "$out/proverb" > runs.jsonl
python3 invalidation.py "$out/proverb" > changes.jsonl
bash prefix.sh "$out" > prefix.csv
bash sysroot.sh "$out" > sysroot.csv
python3 summary.py > summary.txt
```

* Every CLI sample starts a fresh process. Wall time runs from just before invoking the command to process exit. Source writing and test fixture generation are excluded. The driver also reports time inside the command and counts of reuse. Timings are rounded by the driver before parsing. Wall time and stages have different boundaries. Worker times overlap and are excluded from stage sums.
* At each size the harness creates a package of ten modules with uniform small functions returning u32. The test variant adds 100 tests, each making one call. The focused test calls the first function of the first module. A selected edit changes the literal in that body to a new value. An unselected edit changes the first function of a different module. Every edit case uses a distinct literal. The initial command for each package is excluded from medians. There are seven rounds per size, run in a fixed order with warm OS caches. The unchanged focused case can reuse a previous full-suite runner. The list case also changes the selected leaf, then requests discovery only. It approximates the cost before execution, without precisely instrumenting that boundary.
* The Chapter 13 variant uses the same ten modules without the tests. It checks the edited package, checks it unchanged and emits an object after a further edit. The smoke run initializes the sysroot. There is no final link or test execution in those samples.
* The invalidation probe runs a sequence of edits in unselected module m9. The original file is restored and the focused command rerun between independent changes. This trace was taken while another process prepared the sysroot. Only reuse counts are relevant. Read the counts as a trace of this sequence, not independent trials.
* The separate Rust microbenchmark alternates the order of two public type-checking functions on the same already resolved input inside one process. There are two warmups and 16 recorded pairs per size. It excludes prefix construction, parsing, final destruction, elaboration, Core validation and code generation. Both paths must have zero errors. This comparison measures cost only and cannot establish semantic equivalence.
* The additional admission probe checks positive and negative behavior, including an unselected out-of-bounds access. It is independent of the timing samples.

These inputs deliberately isolate scaling with the amount of unrelated code. They do not represent proof-heavy, highly generic or long-running applications. To change sample count and sizes use e.g. `REPS=10 SIZES="100 1000" python3 measure.py "$out/proverb"`. Sizes must be multiples of ten and at least 100.
* The sysroot microbenchmark reconstructs the public load operations in 11 fresh processes on the stored 64-bit file. It separates initialization of the prelude, validation of the term store, decoding, freezing and logical admission. The numbers are independently measured and exclude process startup.

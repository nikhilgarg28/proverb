# LLVM targets and the remaining gaps to Rust

With native targeting and Rust's own LLVM 23.1.5 library, **Proverb was
faster than Rust or within 5% on 16 of 23 rows**, and within that margin
or faster on 22 of 23 against overflow-checked Rust. Nine paired medians
favored Proverb against default Rust. I excluded only the deliberately
unequal historical Collatz row. A 5% margin here is a practical threshold,
not a statistical test. The [full measurements](#native-target) include
every variant and both LLVM versions.

For the fastest observed native variant of each problem, eight of ten
Proverb medians were within 5% of Rust. The two exceptions were **Collatz
and the odd-only sieve**. This comparison selects variants on the measured
data and divides medians. It helps prioritize work. Rerun the chosen
variants on independent inputs before using them as defaults.

| Problem | Proverb 23 | Rust | Proverb / Rust |
|---|---:|---:|---:|
| Fibonacci | 6.22 ns | 6.21 ns | 1.00× |
| Ackermann | 1.71 ns | 1.67 ns | 1.02× |
| Collatz | 749 µs | 502 µs | 1.49× |
| Sieve | 16.75 µs | 11.92 µs | 1.41× |
| Matrix product | 3.085 µs | 3.194 µs | 0.97× |
| Dot product | 1.393 µs | 1.404 µs | 0.99× |
| Quicksort | 5.654 µs | 5.443 µs | 1.04× |
| Lower bound | 3.100 µs | 2.987 µs | 1.04× |
| FNV-1a | 81.27 µs | 78.12 µs | 1.04× |
| Histogram | 6.356 µs | 6.477 µs | 0.98× |

Native targeting reduced Proverb's two-row matrix time by 63% and the
i-k-j version by 59% using paired ratios. Both improved in all 11 rounds.
The i-k-j row alone exaggerates Proverb's advantage over Rust. Native Rust
emitted 64 packed multiply instructions and 281 `vmovdqu64` instructions
in the function compared with 8 and 4 in Proverb. These are static counts.
Rust's two-row kernel is competitive. On this host the native odd-only
sieve took 18% more time than portable code in Proverb 23. The follow-up
keeps native targeting opt-in and measures a pointer-width sieve on LLVM 23.

## Where to work next

### 1. Preserve error semantics while proving more additions

I re-ran the remaining arithmetic gaps in a separate native experiment
with LLVM 23. The second Rust version follows Proverb's control flow and
returns the same sentinel on invalid input or arithmetic failure. The
wrapping probe retains input guards and changes the arithmetic contract.
These are diagnostics only. Medians below are in milliseconds per call.

| Kernel | Default Rust | Rust with explicit flags | Proverb with explicit flags | Proverb wrapping probe |
|---|---:|---:|---:|---:|
| Recursive Fibonacci | 17.31 | 27.61 | 27.91 | 17.51 |
| Recursive Ackermann | 3.42 | 5.41 | 4.53 | 4.09 |
| Straightforward Collatz | 11.27 | 16.57 | 15.68 | 11.66 |
| Memoized Collatz | 0.481 | 0.749 | 0.710 | 0.492 |

* **Collatz.** The flag-handling Rust version uses the same helper and
  step accounting as Proverb. With these semantics the time gap disappears.
  First prove the shift-plus-one bound. Then establish distinct bounds for
  the next trajectory value, step count, cached length and aggregate sum.
  Try a checked helper with a proved fast path. Retain the failure path on
  unproved values. Exhaustive testing of this finite input set alone gives
  the optimizer no proof.
* **Fibonacci.** Rust's default recursive helper has one recursive call
  and a loop. The explicit overflow result in Proverb leaves two recursive
  calls. Preserve the failure semantics when attempting reassociation.
  Prefer the existing proved paired loop for speed. It already brings the
  1.82× gap in the flag-returning optimized row to a paired ratio of 1.00×.
* **Ackermann.** Proverb tests the sentinel after the recursive call.
  Prove a result range for the inner call before trying to remove this
  test. The wrapping probe still trails default Rust. Inspect the extra
  function prologue and base-case path next. The optimized shift takes
  about the same time as the identity harness and needs batched independent
  inputs before further tuning.

### 2. Isolate index width and frame pointers in the sieve

A scratch change to [the odd-only sieve](sieve/odd.prvb) widened the length,
candidate and multiple indices to `usize` and removed the subscript casts.
The native LLVM 23 median fell from **15.62 to 11.40 µs**, alongside Rust
at 11.47 µs. The existing row keeps u32 indices in all languages. Add a
matched pointer-width variant and test several sizes before making a
compiler transformation. Widening modular arithmetic in general would be
incorrect without a proof that the intermediate values fit.

Rust with `-Cforce-frame-pointers=yes` took 15.64 µs on the same sieve.
Proverb currently requests frame pointers on every function. This suggests
investigating register pressure and addressing modes. It does not establish
a single cause. Forcing frame pointers changed little on lower bound, FNV-1a
and dot product. Preserve useful stack traces by default while evaluating
an explicit release option. LLVM 19 also did well on the existing sieve,
with a paired 1.03× ratio to native Rust against LLVM 23's 1.35×.

### 3. Measure smaller gaps without selecting favorable cases

* **Quicksort.** I used kept facts `slot <= i` and `i <= end`, updating
  both on each branch of the partition loop. This removed the two explicit
  slot guards. Plain quicksort went from 7.67 to 7.30 µs. The hybrid went
  from 5.24 to 5.29 µs. Check sorted, repeated and random keys before
  changing the benchmark. A blanket check-removal pass has weak support here.
* **Matrix and dot products.** Keep the contiguous and two-row kernels.
  Sweep dimensions around vector widths and cache sizes. Separate input
  generation from arithmetic and track generated function size and spills.
* **Binary search and histogram.** Test less predictable queries and vary
  histogram skew. The current seeds repeat, and the native median ratios
  already favor Proverb on both variants of each.
* **FNV-1a.** The native scalar row was 5% slower by paired median. In the
  repeat it was 76.99 versus 75.96 µs, with a paired ratio of 1.00×. The
  recurrence is serial. Test independent buffers separately and keep the
  one-stream hash unchanged.

[Diagnostic samples](records/p0-controls.csv) use a warmup and eleven shuffled
rounds with the same four timed answers on CPU 0. The labels `rustflags`
and `rustfp` denote matched Rust error handling without and with forced
frame pointers. `fp` enables frame pointers on the ordinary Rust source.
`branch` denotes the quicksort proof experiment. `usize` and `wrap` denote
the sieve and arithmetic probes above. No diagnostic variant is substituted
into either full comparison.

## What changed

The [LLVM backend](../../compiler/crates/backend_llvm/src/lower.rs) now
emits a single memset of the full temporary for repeated literal integer
zeros. It leaves nonzero and dynamic initializers on the existing path.
This removes the exponentially growing copy sizes from the optimizer's
input. No analysis of later writes or assumptions about aliasing are needed.

The measured revision defaulted to portable x86-64 with LLVM 19.
[Subsequent work](PROOFS.md) changes the default library to LLVM 23. Use `--target-cpu native`
for a deployment host or select a specific x86-64 level from v2 through v4.
LLVM sees the CPU and feature overrides in both the optimizer and the
target machine. Retained IR carries nondefault settings. The driver builds
a fresh LLVM object on each invocation. Cranelift's object cache is separate.

### Compiling the 100,001-element Collatz table

I alternated the old and new release drivers in three pairs on CPU 0,
using LLVM 19.1.7, default x86-64, warm library caches, identical input
and fresh output paths. The order was new/old, old/new, new/old. Every
object linked and returned the expected four-call checksum of 43,014,435.
The first pair overlapped other validation work on this VM and shows
substantial contention. The table includes it.

| Median of three | Before | After |
|---|---:|---:|
| LLVM optimization | 16,025 ms | 65.9 ms |
| Driver wall time | 16,905 ms | 351 ms |
| User + system CPU time | 15.60 s | 0.36 s |

The change makes the whole build about 48× faster here. This result is
specific to a large repeated array in an otherwise small program. The
[compile samples](records/p0-compile.csv) include all six measurements.
The shared-stage control in [the compile log](../log.jsonl) excludes LLVM.

### A separate large-array cost in proof checking

I also tried a program that reads the last element of a repeated array.
Save this as `size.prvb` and run `proverb check size.prvb --timings-json size.json`.
Vary the length and final index together.

```proverb
fn main() -> u32 {
    let a = [0u32; 32769];
    let b = [16909060u32; 7];
    if a[32768] == 0 && b[6] == 16909060 {
        0
    } else {
        1
    }
}
```

| Array length | Old chapter13-check | New chapter13-check |
|---|---:|---:|
| 1,024 | 85 ms | 55 ms |
| 8,192 | 763 ms | 729 ms |
| 32,769 | 5,330 ms | 5,337 ms |

One run per compiler and size, with both drivers running concurrently.
These are diagnostic samples. `check` never invokes LLVM, and both drivers
exhibit the growth. Returning the element directly without the comparison
and second array took 5.3 ms in that stage even at length 100,001.
Isolate the condition and second array next. Profile proof construction
and normalization before deciding whether to represent repeated values
more compactly. Both LLVM versions tested here (19 and 23) also
ran the two-array program successfully with length 100,001.

## Measuring runtime

The [measured revision](https://github.com/nikhilgarg28/proverb/commit/0ecb3551561eb4f1c1a33d2b9b86c4ba6d256508)
includes [main at bef754bfc](https://github.com/nikhilgarg28/proverb/commit/bef754bfcbbd886c1d34bd955028cc89c641790e).
I used GCC 14.2, rustc 1.100.1, Debian LLVM 19.1.7 and the actual LLVM
23.1.5 library shipped with this rustc. Equal LLVM versions still permit
different frontend IR, optimization pipelines, frame pointers and error
paths. One shared Linux VM exposed an AMD EPYC 9V74 and a four-CPU quota.

To repeat each comparison separately, build the driver in release mode
and use the [regular runner](README.md). On Linux with this Rust toolchain
the real shared object is named `libLLVM.so.23.1-rust-1.100.1-stable`.
Use an absolute path to the ELF library. Some similarly named files are
linker scripts. Set it to the absolute path of libLLVM-19.so for the LLVM 19 control.

```sh
(cd compiler && cargo build --release --locked -p proverb-driver)
export PROVERB_LLVM_LIBRARY="$(rustc --print sysroot)/lib/libLLVM.so.23.1-rust-1.100.1-stable"
for target in x86-64 native
do
  python3 perf/runtime/run.py --proverb compiler/target/release/proverb \
    --compiler-revision "$(git rev-parse HEAD)" --target-cpu "$target" \
    --cpu 0 --rounds 11 --seconds 0.052
done
```

For these tables I used the runner's validated builds in separate checkouts
and timed the two targets together. Both passed all 121 configurations,
including dev and identity. I rebuilt and validated the 48 Proverb release
cases with LLVM 19 as an additional control. Each round shuffled workload
groups and then all ten release builds within each group, with seed 328.
The two identity controls formed their own group. All timed processes ran
one at a time on CPU 0. Calibration aimed for 52 ms with at least four
calls, then one warmup. Each sample checked all four inputs and its timed
checksum. The [raw CSV](records/p0-runtime.csv) includes all 2,662 samples.
Other compiler checks ran on separate cores during part of the experiment.
Repeat small differences on dedicated hardware before making decisions.

The tables show median **nanoseconds per call**. Ratios use the median of
eleven paired time ratios. Smaller is faster. The win count compares
Proverb 23 with default Rust. Checked Rust enables integer overflow checks.
The historical Collatz row uses unequal algorithms. Optimized Fibonacci
also differs for C. Setup, data generation and any checksums inside kernels
remain timed. The four hot inputs and small fixed sizes limit generalization.

## Native target

Identity median 1.65 ns. Times below are in ns per call.

| Workload | Variant | C | Rust | Rust checked | Proverb 19 | Proverb 23 | 23 / Rust | Faster rounds | 23 / 19 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| fibonacci | idiomatic | 9,705,520 | 18,168,636 | 30,316,962 | 29,405,763 | 28,875,559 | 1.54× | 0 | 0.96× |
| fibonacci | optimized | 9.25 | 6.21 | 11.08 | 10.78 | 11.63 | 1.82× | 0 | 1.04× |
| fibonacci | proved | 10.34 | 6.44 | 6.22 | 6.34 | 6.22 | 1.00× | 6 | 0.98× |
| ackermann | idiomatic | 2,307,922 | 3,842,294 | 5,778,505 | 5,761,452 | 5,455,885 | 1.39× | 0 | 1.00× |
| ackermann | optimized | 1.63 | 1.67 | 1.75 | 1.70 | 1.71 | 1.05× | 5 | 1.00× |
| collatz | idiomatic | 13,991,091 | 11,562,163 | 21,114,206 | 16,487,421 | 16,024,046 | 1.40× | 2 | 0.98× |
| collatz | optimized | 679,202 | 502,145 | 755,085 | 712,780 | 748,715 | 1.44× | 1 | 1.07× |
| collatz | legacy | 670,165 | 580,289 | 846,790 | 14,722,090 | 15,233,914 | 26.55× | 0 | 1.02× |
| sieve | idiomatic | 67,236 | 102,396 | 103,995 | 102,794 | 105,863 | 1.04× | 3 | 1.07× |
| sieve | optimized | 27,246 | 49,738 | 49,798 | 24,958 | 25,248 | 0.51× | 11 | 1.04× |
| sieve | odd | 12,661 | 11,916 | 12,024 | 12,064 | 16,753 | 1.35× | 1 | 1.28× |
| matmul | idiomatic | 7,922 | 3,708 | 4,006 | 3,312 | 3,490 | 0.98× | 8 | 1.01× |
| matmul | optimized | 6,024 | 21,447 | 21,733 | 4,030 | 3,691 | 0.19× | 11 | 0.99× |
| matmul | pairs | 5,711 | 3,194 | 3,142 | 3,430 | 3,085 | 0.98× | 6 | 0.95× |
| dot | idiomatic | 2,883 | 1,404 | 1,424 | 1,521 | 1,393 | 1.01× | 5 | 0.99× |
| dot | optimized | 2,918 | 1,420 | 1,399 | 1,520 | 1,511 | 1.01× | 5 | 0.98× |
| quicksort | idiomatic | 8,014 | 8,149 | 7,977 | 8,853 | 8,742 | 1.03× | 4 | 1.02× |
| quicksort | optimized | 11,718 | 5,443 | 5,344 | 5,439 | 5,654 | 1.02× | 2 | 1.00× |
| binarysearch | idiomatic | 5,783 | 6,394 | 6,896 | 5,271 | 5,625 | 0.85× | 10 | 1.04× |
| binarysearch | optimized | 2,827 | 2,987 | 3,090 | 2,999 | 3,100 | 0.98× | 7 | 1.02× |
| fnv1a | idiomatic | 86,559 | 78,121 | 79,697 | 82,813 | 81,275 | 1.05× | 1 | 1.05× |
| fnv1a | optimized | 78,463 | 86,324 | 75,614 | 75,419 | 85,210 | 1.02× | 5 | 1.04× |
| histogram | idiomatic | 7,763 | 6,477 | 6,211 | 6,489 | 6,356 | 0.99× | 6 | 1.01× |
| histogram | optimized | 8,112 | 6,536 | 6,427 | 6,545 | 6,545 | 0.99× | 6 | 0.98× |

## Portable x86-64

Identity median 1.64 ns. Times below are in ns per call.

| Workload | Variant | C | Rust | Rust checked | Proverb 19 | Proverb 23 | 23 / Rust | Faster rounds | 23 / 19 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| fibonacci | idiomatic | 9,544,845 | 19,157,336 | 28,904,700 | 30,152,460 | 28,215,012 | 1.56× | 1 | 0.96× |
| fibonacci | optimized | 9.11 | 5.92 | 11.25 | 11.35 | 11.68 | 1.99× | 0 | 1.02× |
| fibonacci | proved | 10.44 | 6.18 | 6.04 | 6.07 | 6.42 | 1.02× | 5 | 1.04× |
| ackermann | idiomatic | 2,380,643 | 3,763,385 | 5,589,341 | 5,768,397 | 5,755,060 | 1.42× | 0 | 0.99× |
| ackermann | optimized | 1.63 | 1.68 | 1.62 | 1.69 | 1.94 | 1.17× | 2 | 1.07× |
| collatz | idiomatic | 14,310,317 | 11,624,810 | 18,879,962 | 16,300,558 | 16,340,025 | 1.31× | 1 | 1.00× |
| collatz | optimized | 702,306 | 575,073 | 799,725 | 679,458 | 711,997 | 1.10× | 3 | 1.01× |
| collatz | legacy | 783,108 | 631,340 | 819,204 | 14,902,110 | 15,263,651 | 24.18× | 0 | 0.96× |
| sieve | idiomatic | 67,088 | 84,962 | 79,449 | 78,823 | 77,000 | 0.91× | 10 | 0.96× |
| sieve | optimized | 26,410 | 30,444 | 29,197 | 33,697 | 36,579 | 1.09× | 5 | 1.00× |
| sieve | odd | 12,657 | 13,352 | 12,720 | 12,932 | 13,634 | 1.02× | 4 | 1.05× |
| matmul | idiomatic | 13,574 | 9,626 | 9,363 | 9,869 | 9,576 | 1.01× | 5 | 0.96× |
| matmul | optimized | 10,534 | 8,741 | 8,581 | 8,371 | 8,516 | 0.98× | 8 | 1.03× |
| matmul | pairs | 10,412 | 8,796 | 9,228 | 9,527 | 9,067 | 0.98× | 7 | 0.91× |
| dot | idiomatic | 3,069 | 1,511 | 1,497 | 1,542 | 1,547 | 1.04× | 5 | 0.96× |
| dot | optimized | 3,299 | 1,647 | 1,621 | 1,626 | 1,645 | 1.02× | 5 | 1.05× |
| quicksort | idiomatic | 7,636 | 8,283 | 8,123 | 8,769 | 8,514 | 1.03× | 3 | 0.97× |
| quicksort | optimized | 11,747 | 6,077 | 5,895 | 6,647 | 6,520 | 1.14× | 4 | 1.00× |
| binarysearch | idiomatic | 6,441 | 7,024 | 6,838 | 6,459 | 6,230 | 0.92× | 9 | 0.97× |
| binarysearch | optimized | 2,942 | 3,009 | 2,996 | 2,860 | 2,905 | 0.98× | 7 | 1.00× |
| fnv1a | idiomatic | 85,366 | 80,431 | 78,397 | 89,841 | 81,403 | 1.00× | 5 | 0.99× |
| fnv1a | optimized | 78,676 | 75,573 | 78,652 | 75,855 | 78,147 | 0.99× | 7 | 1.01× |
| histogram | idiomatic | 7,831 | 8,066 | 7,840 | 8,819 | 7,851 | 0.97× | 7 | 0.99× |
| histogram | optimized | 8,528 | 8,080 | 8,019 | 8,049 | 9,404 | 1.01× | 5 | 1.12× |

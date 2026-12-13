# Release measurements on main, December 13

The baseline is the runtime branch at d7fcd630, including CPU selection.
The second build adds complete-overwrite recognition. Both generate release
code with LLVM 19. The driver binaries themselves were built with different
Rust profiles and the second included work on union proofs. Do not compare
their compilation times. No benchmark here uses a new union or a partial
type. In particular, this measures the benefit of avoiding initial writes
on existing checked array programs, independently of the new library.

## Method

On an AMD EPYC 9V74 Linux VM, pin one process at a time to CPU 2, calibrate
the timed interval to at least 50 ms, then shuffle all 48 executables in
each of nine rounds. Repeat the experiment on the same objects. Check both
the small inputs and each timed checksum. The optimized source in each
language is fixed across targets. Rust uses opt-level 3 with wrapping
arithmetic, GCC uses -O3. The default Proverb CPU is x86-64. Use native
only when building for the machine that will run the result.

```sh
python3 compare_release.py /path/to/before /path/to/after --cpu 2 --output pairs.json \
  --program dot --program binarysearch --program quicksort --program matmul \
  --program collatz --program sieve
```

[First run](records/main-release.json) and [repeat](records/main-release-repeat.json)
include driver hashes, object hashes, tool versions, linked text sizes and
individual timings. The VM was shared with other builds and checks. These
are observations on this host. Small differences can change sign.

## Results

Each entry is the median in microseconds for run 1 / run 2. Both Proverb
columns and both comparison languages target the host CPU.

| Kernel | Proverb before | Proverb after | Rust | GCC |
|---|---:|---:|---:|---:|
| dot | 1.411 / 1.444 | 1.298 / 1.236 | 1.405 / 1.396 | 2.668 / 2.907 |
| matmul | 3.485 / 3.562 | 3.329 / 3.451 | 16.257 / 18.319 | 5.715 / 5.655 |
| binarysearch | 2.796 / 2.756 | 2.610 / 2.698 | 2.782 / 2.827 | 2.639 / 2.631 |
| quicksort | 5.426 / 5.370 | 5.149 / 5.790 | 5.275 / 5.538 | 11.137 / 11.279 |
| collatz | 542.041 / 479.977 | 467.576 / 523.958 | 542.715 / 553.140 | 539.377 / 581.889 |
| sieve | 22.077 / 23.874 | 22.213 / 22.261 | 43.613 / 46.581 | 23.822 / 26.891 |

Dot product is the clearest result. The optimized LLVM IR loses two
4096-byte memset calls and retains the seed recurrence and vector reduction.
Native time falls 8% and 14% across the two runs, portable time 11% and
8%. CPU tuning has the largest effect on matrix multiplication. The extra
benefit of omitting fills there is small. Native Rust matrix multiplication
is unusually slow in both runs, so the result should not be generalized to
other Rust implementations or chips.

Quicksort and binary search show why counting eliminated stores is
insufficient. Portable quicksort regressed both times. Changed code size,
alignment and loop scheduling warrant further investigation. Collatz and
sieve are controls. Their object hashes are identical before and after,
even when elapsed time changes considerably. Attribute no speedup to the
pass for either control.

## Boundary of the optimization

In release LLVM lowering only, look for a local integer array filled by
the first loop, starting at zero, comparing against its exact length and
advancing by one. Require a direct assignment to the current element
on the only path to the back edge. Replace the old element read that
erasure uses for assignment with its known initializer. Reject escaping
references, other observations, shared statement subtrees, conditional
writes and incomplete coverage. The pass changes neither the source
semantics of a repeated array nor the proof obligations on a program.

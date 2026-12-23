# Checked guards and aliasing

## What reached machine code?

[Shared guard folding](../../compiler/crates/codegen/src/optimize/guards.rs)
eliminates a checked comparison before packing. In the
[source test](../../compiler/crates/testkit/tests/backends.rs), the
subtraction and a bounded return reduce three branches to one. The
call that produced the bounded value remains. The remaining branch
tests the unknown right operand. The pass does no proof search.

For a standalone unsigned `remaining = n - limit` with a checked
`limit <= n`, followed by `if n < limit { return 4294967295; }`,
both builds produced the same ten-byte native function. LLVM 23
already had an assume and an unsigned no-wrap subtraction. No LLVM
speedup is attributed to the shared rewrite. The JSON, resizing map
and DEFLATE controls also had byte-identical objects with shared
rewrites enabled and disabled on this compiler.

The [DEFLATE match](streams/JSON.md#do-checked-bounds-help-outside-json)
has a different requirement. Its bound is 258. The proof relates
a length and two bases to the physical capacity. The logical end can
still stop the loop earlier. Replacing wrapping cursors with
base-plus-offset expressions would additionally require proving
their correspondence at entry and preserving it on every backedge.
That change remains in the benchmark source.

## Aliasing experiment

Rust 1.100.1 at `-O` gives a shared and mutable pair of fixed u32
arrays `noalias` on both pointers and `readonly` on the shared one.
It also provides alignment, readable byte counts and other facts.
The [LLVM backend](../../compiler/crates/backend_llvm/README.md#memory)
now supplies the first two attributes on eligible internal signatures
in checked release executables. Two shared arguments may be identical.

The benchmark uses the [stream adapter](streams/adapter.rs) with
external, separate 2 MiB buffers. The adapter exports a private function
to C, so it has no checked executable entry. A temporary measurement
build enabled the same definition attributes for this explicitly
disjoint harness. The production library and the existing overlapping
buffer tests do not opt in. The [executable test](../../compiler/crates/testkit/tests/backends.rs)
uses the real sealed entry, passes one array twice as shared, and
checks the observable result of two side-effecting short circuits.

The three workloads take a runtime byte count n, reject n above
2,097,152 and loop over i from zero to n exclusive, returning n.
The statements inside the loop are

* Copy uses `y[i] = x[i]`.
* XOR uses `y[i] = x[i] ^ 19` (blend in the records).
* Sum uses `y[0] = y[0].wrapping_add(x[i])`.

LLVM replaced the copy loop and its pointer-distance test with
`llvm.memcpy`. XOR retained the vector loop and lost the overlap check.
Sum was already vectorized. Native function lengths fell from 390 to
55 bytes, 414 to 252 bytes and 453 to 310 bytes respectively.

### Runtime

Each cell shows both runs. Ratios above one favor the borrow attributes.
Each ratio is the median of 41 paired control times divided by annotated
times. Measurements used the host CPU target on Linux x86-64 with
LLVM 23, shuffled order, thread CPU time pinned to CPU 2, and a C
loop calling a shared object via a function pointer. Buffers were
64-byte aligned. Each batch used 50,000,000 / (n + 100) calls for copy
and XOR, 3,000,000 / (n + 100) for sum, with integer division. Each
implementation's output was checked before timing. [Raw ns per call](records/borrows.csv).

| Bytes | Copy | XOR | Sum |
|---:|---:|---:|---:|
| 31 | 1.185 / 1.284 | 0.920 / 0.954 | 0.891 / 1.091 |
| 128 | 1.296 / 1.361 | 0.989 / 1.003 | 1.175 / 1.000 |
| 256 | 0.677 / 0.659 | 0.875 / 0.872 | 1.000 / 0.999 |
| 1,024 | 0.893 / 0.895 | 1.155 / 1.018 | 1.013 / 1.013 |
| 8,192 | 0.925 / 0.945 | 0.953 / 1.034 | 0.999 / 0.994 |
| 65,536 | 1.003 / 0.996 | 0.899 / 0.949 | 0.999 / 1.000 |
| 1,048,576 | 0.986 / 1.027 | 0.997 / 0.964 | 0.999 / 1.000 |
| 2,097,152 | 1.019 / 0.987 | 0.983 / 0.915 | 0.994 / 0.997 |

Smaller code had mixed runtime consequences. In particular, switching
to the system copy routine helped short copies but cost about 50% more
time at 256 bytes. The DEFLATE encoder produced identical compressed
bytes for all eleven Canterbury files. Its throughput ratios across
two groups of 21 and 20 rounds were 0.94 and 1.08. No consistent win.
The original [source improvement](streams/JSON.md) is a separate comparison.

### Compile cost

Median backend ms over seven fresh processes per cell. Sum lowering,
verification, optimization and emission within a trial. Packing is
included in lowering. These wall times include LLVM startup and are
noisy. The control disables the shared scalar policy. The shared
column enables that policy. The last column additionally enables
borrow attributes in the experiment. No frontend stage changed.
[Raw times and object sizes](records/guards-compile.csv).

| Input | Control | Shared | Shared + borrow |
|---|---:|---:|---:|
| Guard | 10.90 | 11.13 | 11.48 |
| Copy | 21.30 | 18.79 | 12.23 |
| XOR | 19.02 | 20.07 | 17.34 |
| Sum | 19.39 | 19.18 | 16.92 |
| JSON | 193.43 | 210.67 | 217.52 |
| Map | 37.05 | 38.55 | 37.91 |
| DEFLATE | 148.62 | 149.41 | 153.76 |

For JSON the objects were identical in all three cases. Median lowering
was 2.41, 2.55 and 2.31 ms respectively. Backend totals alone cannot
establish the incremental cost of the guard rule. The two policies
share the same compiler and the planner may still analyze candidates.

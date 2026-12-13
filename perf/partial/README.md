# Checking staged record initialization

The programs isolate the cost of checking slot writes inside a derived
product. Both finish and reopen the record before reading it. In
[packet](packet.prvb) the two array elements are written in reverse
order. In [combo](combo.prvb) two tuple writes precede two array writes.
These programs stress the terms that describe field updates. They do
not measure execution of the generated program.

The comparison uses two development drivers built on the same Linux VM
with the following command from `compiler/`.

```sh
cargo build --locked -p proverb-driver \
    --config 'profile.dev.package.proverb-elab.opt-level=0' \
    --config 'profile.dev.package.proverb-driver.opt-level=0'
```

Save each driver in a different directory alongside its own sysroot.
An absent sysroot is built during warmup. Run from the repository root.

```sh
python3 perf/partial/compare.py --before /tmp/before/proverb \
    --after /tmp/after/proverb --output /tmp/checks.json
```

The script warms both sysroots and then runs each program with the new,
old, old and new drivers, checking the exit code on every invocation.
The [raw samples](checks.json) include the executable hashes, elapsed
time and child CPU time. They compare the checked array-field driver
built before the snapshot refresh in bd39d6d3 with the interning changes
in 385ec388. Each sample includes process startup and loading the library.
Concurrent builds and tests affected elapsed times.

The checker used to expand the old snapshot at every
unchanged field. A case on that field could duplicate the expanded tree
again. The new lowering uses the same pair constructors and projections
but shares already interned terms within the current scope. A lambda
body gets a separate cache. A test compares the exact kernel term with
tree lowering and checks that an ill-typed update is still rejected even
after its field is overwritten.

## Measurements

The runs use the same AMD EPYC 9V74 VM. The [second set of
samples](checks-repeat.json) was collected concurrently using the same
drivers, order and byte-identical input files at a different path. These
are two small batches under shared load. The table pools four warm checks
per driver and reports the median process CPU time in seconds.

| Program | Before | After | Time ratio, before / after |
|---|---:|---:|---:|
| Packet with array | 2.89 | 1.65 | 1.75× |
| Tuple and array | 45.99 | 16.45 | 2.80× |

The small example still costs seconds. These probes measure development
builds of the checker with unoptimized elaboration. Neither the absolute
times nor the ratios predict release runtime speed. As an independent
correctness check the release builds of the two programs returned 4 and
7 respectively on C, Cranelift and LLVM.

## Checking constant subscripts

For an access at a literal index the compiler can solve the closed bound
before expanding any previous writes. It still builds a proof for the
kernel to check. The tag and the value stored at the index remain separate
obligations. Bounds alone cannot justify a read or a conversion.

The [additional samples](checks-aggregates.json) compare 6e2109fd
with the literal-bound and array-update proof changes. The runs used
the same VM and development driver settings as above, with the standard
library already built. Each figure is the median of two child CPU times.
Other builds were running. These samples predate the separate change
for locally declared opaque record elements, which neither program uses.

| Program | Before | After | CPU time reduction |
|---|---:|---:|---:|
| Packet with array | 1.888 s | 1.593 s | 16% |
| Tuple and array | 14.352 s | 9.540 s | 34% |

For a payload equality the checker rewrites the array read inside the
original comparison of logical models. This works for a scalar, where
the comparison can project the underlying number, and for a slot,
where it must also preserve the tag. The driver tests require both
the updated value and the unchanged value at the other index. Changing
either equation fails the check.

## Filling a pair

[The builder](filling.prvb) uses two slots, a length, and a separate
checked step at each index. The code is generic over copyable payloads.
The second step preserves the exact snapshot of the first. The final
step gets the two payloads in order through the ordinary checked
`finish` call. The example returns 27 on inputs 2 and 7. The driver
tests change the order, repeat a write, finish too early, and falsify
each field's postcondition.

The two explicit steps allow each claim to mention one literal index.
Generalizing this example to an arbitrary length needs const parameters
in the Chapter 13 pipeline and a proof of the prefix and suffix across a
dynamic write. The Lean model proves the prefix invariant for all lengths.

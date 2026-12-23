# What survives proof erasure?

The checker already saw `needs`, local proofs and loop invariants. Erasure
used to drop these binders, preserving only selected consequences such as
no-wrap arithmetic. The new [projection](../../compiler/crates/erase/src/chapter13/body/orders.rs)
retains a small, exact language of unsigned comparisons. It never calls
a solver. It can use a relation at a loop head because the checked jump
supplies it on every arrival. A fact about a mutable input's entry value
would be insufficient after a write.

[Shared folding](../../compiler/crates/codegen/src/optimize/orders.rs)
can use a copy, a weaker constant bound, the reverse of a failed test,
or a two-edge chain. The backend exports residual relations
over parameter slots and literals at the corresponding sites. This covers neither arbitrary propositions nor
equalities involving computed expressions such as `i + len <= end`.
It deliberately gives up at unresolved aliases, calls and control-flow
merges. C and Cranelift need no new instructions.

## What Rust tells LLVM

For a leaf that copies one element between two arrays of 256 u32s, Rust
1.100.1 at -O passed both pointers as `noalias nofree noundef align 4
captures(none) dereferenceable(1024)`, adding `readonly` for the source
and `writeonly` for the destination. These are optimized IR attributes,
some of which LLVM may infer itself.

Proverb already exported exclusivity and read-only access on [eligible
internal definitions](GUARDS.md). Eligible leaves now also get
`nocapture` (LLVM 23 spells this `captures(none)`). A call with an
entire private stack slot passes `noundef nonnull align 8` and its exact
dereferenceable byte count. This follows from the backend's own alloca.
A forwarded reference or projected field lacks that argument. A mutable
borrow alone does not establish write-only access. We still leave
`nofree`, write-only behavior and general scalar definedness to LLVM.
The stream adapter exposes a raw external entry, so these timings cannot
establish a gain from sealed entry attributes.

## Reproduction

From the repository root with the release driver and LLVM 23 available,
run the following with an unused output directory and an allowed CPU.

```sh
python3 perf/runtime/streams/orders.py --driver compiler/target/release/proverb \
    --cpu 2 --cache /tmp/corpora --out /tmp/orders
```

The [runner](streams/orders.py) uses the [bounded map and decoder](streams/bounds.patch),
the current encoder and the [matched JSON parser](streams/JSON.md).
The [source variants](streams/orders.patch) live outside the default suite.
For each source, `_off` replaces each order with an empty block, keeping
arena indices and existing arithmetic proofs. Thus the comparison includes
both shared consumption and LLVM export. Empty blocks can themselves
affect adjacency-sensitive analyses. This does not measure the pre-change
compiler or isolate individual LLVM passes.

Each run shuffles peers for 21 rounds. The second run reverses file order.
Sum per-call thread CPU time over files in each round, omitting malformed
JSON from throughput. Report the median paired control time divided by
candidate time. Higher is faster. Five fresh backend processes per case
measure lowering, verification, optimization and emission. Packing is
included in lowering. The shared host adds noise, especially during builds.

## Which facts should reach LLVM?

The [lookup probe](streams/orders.py) uses an externally supplied array
index and count. Its two preconditions say `index < count` and
`count <= 2097152`. The fallback for an out-of-capacity index is dead.
Removing only order information produced a 25-byte x86-64 function with
a comparison, conditional jump and fallback. With facts it took 12 bytes,
including the frame, and contained the indexed byte load with no jump.
Both implementations passed 30,006 valid calls each, including the
largest legal index. This is a code inspection, with no throughput claim.

The first implementation exported every order to LLVM. On the bounded
map, testing each of seven facts separately identified one loop-local
capacity bound that reproduced a change from a packed output store to
four byte stores. The object shrank from 1,432 to 1,184 bytes, but
`.text` only fell from 550 to 541. In two 101-round comparisons on
uniform, skewed and bursty keys, throughput fell to 0.930× and 0.932×.
A separately loaded copy of the same all-facts object also lost both
times. See the [first](records/orders-all-map1.csv) and
[reverse](records/orders-all-map2.csv) run. Here `map` and `clone` use
unrestricted export and `map_off` has no orders. To repeat that experiment
remove the parameter filter in the LLVM `Stmt::Order` arm, build the
bounded map with the runner and use `bench.measure` on those three
libraries. Reverse both load and fixture order for the second run.

The shipped policy keeps local facts for shared decisions. Only relations
over parameter slots and literals produce new LLVM assumptions. This
restored byte-for-byte equality with the map control. An assumption can
be valid and still change LLVM's cost decisions for the worse.

## Compile cost

The [compile log](../log.jsonl) includes `medium` on the same machine
using a release benchmark binary built from 708873865 and the updated
compiler. For 1,000 generated functions, best-of-five erasure went from
70.64 to 74.26 ms on one thread and 32.36 to 28.95 ms with all threads.
These measurements include the projection. They exclude LLVM emission.
The opposite movements on a shared host call for caution.

## Application results

All eight final pairs produced byte-identical objects when toggling order
information alone. The unmodified encoder exported no eligible facts.
For identical code even the map measured 1.025× and 1.048×. The offsets
reflect noise. There is no demonstrated application runtime win here.

The following comparison changes **source** with the final compiler.
The baseline in each row uses the original algorithm in this experiment.

| Source experiment | First | Reverse |
|---|---:|---:|
| Checked map probe and cursor increments | 1.016× | 0.991× |
| DEFLATE checked base plus offset | 0.946× | 0.904× |
| DEFLATE locate first unequal byte in a word | 1.008× | 0.995× |
| JSON checked scalar reads, structural | 1.094× | 1.017× |
| JSON checked scalar reads, decoded | 0.883× | 0.897× |
| JSON four groups of eight, structural | 0.946× | 0.888× |
| JSON four groups of eight, decoded | 0.932× | 0.849× |

[Streams](records/orders-stream1.csv) and [reverse](records/orders-stream2.csv).
[JSON](records/orders-json1.csv) and [reverse](records/orders-json2.csv).
Checks covered 117,444 JSON calls, complete map counts, byte-for-byte
DEFLATE output on Canterbury and seven extra inputs, independent zlib
decompression and 250 differential trials including corrupted streams.
The run used a separately built copy of the stream adapter with the
current compiler sources, pinning the process to CPU 2. Concurrent
compilation made [wall times](records/orders-compile.csv) especially noisy.

No benchmark default changed. The mismatch variant added 1,432 object
bytes and failed to improve aggregate throughput reliably. The source
method `trailing_zeros` hit a missing standard-library binding in this
adapter, so the variant tests the low 32, 16 and 8 bits explicitly.
This leaves a potential improvement unmeasured. A useful next experiment
would retain sums bounded by two independently checked inputs and compare
a proof-backed cursor to that first-difference primitive. Keeping the
logical end test is essential even when the storage bound is known.

After the builds completed, I repeated just the backend compilation for
[11 shuffled rounds](records/orders-quiet.csv) on CPU 3 and checked every
object against the first run. Median times in milliseconds follow.

| Workload | Lower off → on | Backend total off → on |
|---|---:|---:|
| Bounded map | 0.84 → 0.80 | 41.27 → 37.12 |
| Bounded decoder | 3.01 → 2.79 | 317.87 → 299.19 |
| JSON | 2.87 → 3.16 | 238.08 → 235.75 |
| Checked DEFLATE prefix | 2.08 → 2.14 | 214.88 → 197.12 |
| Checked map increments | 0.89 → 0.75 | 35.57 → 45.91 |
| Wider JSON scan | 2.50 → 3.04 | 222.40 → 248.01 |

Across all eight matched pairs the median ratio of summed backend time
with facts to time without was 0.978. Individual rounds ranged from 0.44
to 2.43. These data do not establish a compile-time improvement or rule
out a small regression.

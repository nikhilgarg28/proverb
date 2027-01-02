# 05 · Pool and buddy allocators

Two allocation policies manage offsets in a caller-owned arena of up to
64 bytes. The [spec](src/spec.prvb) describes both using one byte of
metadata per payload byte. A free byte has tag 0. A block starts with its
width and continues with tag 255. The program returns offsets and leaves
the payload to its caller. There is no raw memory access.

- `pool_size` maps requests of 1–8 bytes to a fixed eight-byte slot.
- `buddy_size` rounds requests of 1–64 bytes up to a power of two.
  Both policies return zero for unsupported requests.
- `take(tags, width)` takes a positive class width. The [implementation](src/impl.prvb)
  examines offsets `0, width, 2*width, ...` in order. With power-of-two
  widths these are nodes of a binary buddy tree. Splitting and coalescing
  are implicit. Two free adjacent halves become available to a larger
  request exactly when they share a parent. Scanning tags costs more than
  maintaining per-order free lists but gives a simple model for this arena.
- `reset` clears the arena, invalidating any previous allocations.
  `release` consumes evidence of a live span at the current snapshot.
  `try_release` checks a supplied offset at runtime and returns the freed
  width, or zero for an invalid head. Both preserve unrelated bytes.

## Checked guarantees

A successful search returns the **lowest** aligned block that was entirely free,
marks it live, and leaves every tag outside it unchanged. Failure leaves
the entire map unchanged and rules out **every** fitting aligned block.
The proof applies to the selected width. Ask the policy for the width
before calling `take`.

The [scenarios](src/spec.prvb) prove disjointness of two successful
allocations and recovery of the entire arena after an allocation and
release. The [client](tests/arena.prvb) can reuse a freed block to
establish success of a subsequent search, even in a fragmented arena.
In the [first-fit scenario](src/spec.prvb#L187), a caller that knows any
aligned free offset can rule out failure and bound the result by that
offset. The client uses the released address as its bound. These are
guarantees on return.

The metadata is ordinary caller-owned data. Callers must preserve it
between operations. An offset carries no generation or owner identity.
After reuse, a stale offset passed to `try_release` could free a newer
allocation. The [diary](DIARY.md) discusses the distinction between a
current live span and ownership.

## Checks

After [building the driver](../PROGRAMS.md#run-a-benchmark), run from the repository root.

```sh
compiler/target/release/proverb test --manifest-path examples/allocators/Proverb.toml
python3 examples/bench.py allocators --samples 5
```

The independent oracle keeps a boolean bitmap and a table of live
allocations. For each policy it replays 1,024 operations, compares the
chosen offset or failure with an exhaustive search and checks all 64
occupancy bits after every operation. Tests also exercise invalid frees,
size rounding, empty storage and fragmentation across buddy boundaries.

## Work per call

[bench](src/main.prvb) initializes two arenas and replays the same 96
operations under each policy. Each step selects one of 12 handles and
either frees it or requests 1–12 bytes. A checksum incorporates the
chosen offset plus one, the released width or zero for failure. The
[expected results](bench.json) were calculated independently with a set
of occupied byte indices.

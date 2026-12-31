# Check slot arrays without walking the prefix at every write

- **Kind:** task
- **Status:** open
- **Blocks:** checking large array builders and the array implementation of Partible
- **Rules:** `partial.trait.array`, `partial.slot.repeat`, `partial.slot`

## Goal

Check a builder with one write and one proof per element in time proportional
to the number of statements. Check a loop over the same array in time
independent of its length. Keep the rejection for writing a nonempty slot.

## How to verify

Run `proverb check` on a function returning `[Slot<u32>; N]` for each literal
length 256, 1024 and 4096. Start with
`let mut a: [Slot<u32>; N] = [Slot::Uninit; N];` and end with `a`. For the
straight-line case generate the following pair once per index, with the
literal index substituted for both occurrences of the subscript and value.

```proverb-loose
a[0].write(0);
prove!(a[0] === Slot::Init(0));
```

For the loop, maintain an initialized prefix and an empty suffix. This is
the starting proof obligation, before any indexing or mutation in the loop.

```proverb-loose
let mut i = 0usize;
let mut size: @(i <= 256) = _;
let mut filled: @(forall |j: Nat| j < i ==> a[j] === Slot::Init(42)) =
    |_j, _h| unreachable(_);
let mut rest: @(forall |j: Nat| i <= j && j < 256 ==> a[j] === Slot::Uninit) = _;
```

Check that changing an expected value and writing the same index twice
are both rejected. The separate question for non-Copy repeats is in
[empty-slot-repeat-core](empty-slot-repeat-core.md).

## Array implementations

For `impl<T: Partible, const N: usize> Partible for [T; N]` the required
associated type is `[Partial<T>; N]`. Its projection is on a smaller
receiver. Normalize a concrete nested array one dimension at a time,
preserving the syntactic restrictions of RFC 0044
([impl-termination](impl-termination.md)). A projection applied to another
projection in the definition would violate T3. The implementation also
needs a checked way to construct the array with one call to `T::uninit()`
per element, and element lemmas for the three logical maps. Copying the
result of one call does not meet that contract.

## Log

### 2026-12-31, PR #1132

On shared Arm Linux, job 850 took 25.255 s for the straight-line 256 case.
1024 exceeded a 140 s timeout. 4096 hit the job's 9216 MiB limit. Job 861
reported P0312 on the initial empty suffix at all three lengths. No successful
loop timing was obtained. These measurements include driver startup on a
warm build. They do not identify the cost of any individual compiler stage.

### 2026-12-31, projection and struct controls

Job 882 returned 42 for the following smaller projection. This separates
normalizing a nested application from supplying the array operations and
their proofs.

```proverb-loose
trait Piece { type P; }
impl Piece for u32 { type P = u32; }
impl<T: Piece, const N: usize> Piece for [T; N] { type P = [T::P; N]; }
fn main() -> u32 {
    let a: <[[u32; 2]; 2] as Piece>::P = [[42; 2]; 2];
    a[0][0]
}
```

For a struct with one write per u32 field followed by a call to the derived
finish method, 8, 32 and 128 fields took 0.523, 1.189 and 21.196 s to check
respectively. The generated equality proof currently constructs two record
expressions per field. Its source size grows quadratically.

### 2026-12-31, linear source for the struct proof in #1132

The derived proof now writes the constructor once as a curried function.
It proves equality after each argument from the previous equality and
the field equation. The generated source has one fixed set of bindings
per field. Job 921 checked the same 8, 32 and 128 field builders in
0.201, 0.321 and 13.002 s on shared Arm Linux. The timings still grow
faster than linearly. They include type checking and proof checking.
The source size test measures only the generated proof. No change was
made to array proof search or the implementation of indexed writes.

### 2026-12-31, indexed match in #1141

In job 947 the Copy control below passed type checking of the repeat and
failed P0312 on the `Slot::Init(n)` arm. The assignment is to the same
constant index. This case does not need the fieldless repeat rule. Run
against #1132 to exclude the pending borrowed match contracts in std.

```proverb-loose
use std::partial::Slot;

fn empty<T: Copy, const N: usize>() -> [Slot<T>; N] {
    [Slot::Uninit; N]
}

fn main() -> u32 {
    let zero = empty<u32, 0>();
    let mut slots = empty<u32, 7>();
    if zero.len() != 0 || slots.len() != 7 { return 1; }
    slots[6] = Slot::Init(42);
    match slots[6] {
        Slot::Init(n) => n,
        Slot::Uninit => unreachable(_),
    }
}
```

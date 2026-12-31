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

### 2026-12-31, separate repeat, indexing and cleanup failures in #1132

Jobs 1063 and 1068 checked the stack joined with main at 1dc0a15eb5.
Keep the following cases separate when removing the corresponding entries
from the driver's single-file gap list.

- In `partial/repeat.accept.prvb`, returning the array of 100 empty slots
  succeeds. Letting it go at scope exit fails P0311. Implement the array
  case of `partial.drop` for linear payloads. Test a nonempty linear
  element as the negative control.
- In `partial/drop-array.accept.prvb`, checking the file directly reports
  P0225 on `[Trip::uninit(); 8]`. This needs one call per element under
  `partial.slot.repeat`, independently of RFC 0222's fieldless variants.
  The same applies to both `array-of-structs` examples. Keep the rejection
  for an unwritten field when the repeated calls work.
- Returning the slots after the three writes in `partial/finish-array.accept.prvb`
  succeeds. Separately, for seven empty slots of u32, assigning
  `slots[6] = Slot::Init(42)` and matching `slots[6]` still reports P0312
  at the Init arm. The repeat in this control uses a Copy payload.

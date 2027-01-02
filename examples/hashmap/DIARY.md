# 03 · Hash map diary

## Keeping another key readable

I wrote a key, removed a different key and read the first one. My
first thought was to keep the original slot untouched. A lookup can
stop at a different slot before reaching it. The test with keys 0
and 3 puts both at home bucket zero in a table of size three. Replacing
the first key by an empty slot hides the second one.

The [human spec](src/spec.prvb) says that after either operation, for
any key `q` unequal to the edited key and any value `w`, evidence of
`placed(before, q, w)` gives `placed(after, q, w)`. Removing a key
also gives an observation of its previous value. The three operations
in the [completed scenario](src/impl.prvb#L169) need two proof calls.

```proverb
let still = keep(model!(k), _, model!(v), wrote);
read_after_write(snapshots(snap!(m)), model!(k), model!(v), model!(r), still, read)
```

The nicest part was reusing the original read theorem unchanged.
The [independent caller](tests/updates.prvb#L59) takes an arbitrary
slice of insertions and removals. It applies every edit whose key
differs from the protected key. The initial insertion requires room.
Subsequent inserts may fail. The loop carries one proof of visibility
and uses only public contracts. It knows nothing of ranks or slots.
The conclusion is conditional on completing the calls. It does not
claim termination, preservation through growth or preservation of misses.

Most of the work was in the [implementation](src/probe_order.prvb#L271).
The probe must remember that its saved position really is a tombstone
and prove a slot it selects cannot hold a different key. This keeps
the old witness intact. Every earlier position still permits the probe
to proceed. The modified one must be a tombstone or a live key unequal
to the protected one. All others follow from `kept`. I needed the
symmetry law of key equality in the insertion case. Values still only
need `Copy`.

The compiler needed an [intermediate binding](../../issues/destructure-indexed-edit.md)
to destructure a tuple in this loop. It also gave P0300 when I applied
the probe's named guarantee inside a closure in the no-slot branch.
Transporting the whole claim with `subst` across `old === None` worked.

### What fails now

I changed both the deletion marker and its local proof to `Empty`.
The code still described the assignment correctly. It failed with
P0312 at the claim that the next probe could pass that cell. The old
contract let this bug through. Changing only the marker failed earlier
with P0200. The [runner](../check_scenarios.py) checks the stronger
experiment and requires failure at the exact proof site.

I also reversed the guard in the independent client so the edits
targeted the protected key. P0312 stopped the client at the call to
`keep`. This is the point where the keys must differ.

One bug still verifies. Return the existing value at position zero
without deleting it. The protected key survives, and the answer is
correct, but the removed key is still present. The
`collision_across_zero` test caught this. A general absence law also
has to account for duplicates in a caller-supplied table.

### Cost of preserving other keys

All ten tests passed in development and release. The benchmark emitted
identical C before and after the change, 80,122 bytes in each copy.
I compared the previous package at `3107c2909` and this version on
the same release compiler. Four alternating pairs of single-worker
`check --lib --deny-warnings` runs measured child CPU time. The
median fresh check went from 2.03 s to 3.11 s. The median unchanged
check went from 1.98 s to 2.90 s. Other builds were running. The
new package reused 39 of 39 typed bodies, up from 35 of 35. Both
passed `--verify-incremental`. Adding the quantified contracts has
a real checking cost worth profiling even on an unchanged package.

## Two writes in the spec, any number in a client

The [spec](src/spec.prvb) asks for a read after two writes to the same
key. The useful surprise was the **first** proof step. If the table has
one free slot, writing once may fill it. Why can the second write still
go ahead? I wanted the caller to need a capacity proof only once.

I used `put` for the case where the caller has that proof. The existing
fallible `insert` is still available. The new API gives names to the
facts returned by `put` and `get`. Both depend on a specific table
snapshot and key. The [implementation](src/impl.prvb) decides what
`placed` and `observed` mean. The spec fixes what they buy a caller.

- `can_update` rules out a full table of *unequal* keys. Internally
  the visible slot witnesses a key equal to itself.
- `read_after_write` takes the write and read facts for the same state.
  It yields the exact option value, without requiring `V: Eq`.

The two bare `prove!` calls each failed with P0312 when I took away
their proof blocks separately. With the theorems, each block needed only
a snapshot and one call. Changing the final claim **and** the theorem
argument to the first value failed. The old evidence belongs to the
previous snapshot. Skipping the underlying insertion also failed.

The [independent client](tests/updates.prvb) carries one `placed` proof
around a loop. That proves the last value wins for an arbitrary nonempty
list of writes. The running test uses four writes and a single tombstone.
This original proof covers repeated writes to **one** key. The later
[edit loop](#keeping-another-key-readable) covers other keys.

All nine tests passed in development and release. In three samples
of the [existing benchmark](README.md#work-per-call), the median fresh
check took 680.52 ms and the release workload took 6.16 µs per call.
These figures cover the package with the new API. The runtime driver
still exercises the original workload.

## Get after insert

**Proved for a generic client.** On any input slice, if insertion succeeds,
the next lookup of the same key returns exactly `Some(value)` in the model.
If insertion fails, every slot was live with an unequal key, the table is
unchanged and the caller gets the pair back. The empty slice qualifies.
Both claims are checked on return. I didn't prove termination.

The nicest part was [using the proof](tests/map.prvb#L197-L239). Inside
the successful arm of `insert`, these two lines suffice.

```proverb
let answer # (reads, _) = get(&slots, key);
let _exact: @(answer === Some(value)) = reads(model!(value), _);
```

`reads` is the first guarantee of `get`. I give it the value I want.
The last `_` picks up the evidence from `insert`. This rules out both
`None` and a stale hit. The client never opens a model definition or
mentions a bucket. It works for `V: Copy` even when I can't write
`assert(v == value)`. The `Payload` test exercises that case. For a
type with a lossy model the equality is only as precise as that model.

### What made it provable

I initially thought I'd have to prove uniqueness and maintain a valid
table through deletion and growth. The counterexample to that intuition
is a table with two copies of key 2.

| Slot | 0 | 1 | 2 |
|---|---|---|---|
| Before | (2, 1) | (2, 2) | Deleted |
| After inserting (2, 99) | (2, 99) | (2, 2) | Deleted |

The probe visits 2, 0, 1. The stale copy at 1 doesn't matter. What I
need is a path to the write, with **no earlier empty slot or matching
key**. That observation let me prove the round trip without a global
invariant, even for tables built by hand.

1. I added a logical `hash_code` to [Key](src/lib.prvb#L32-L49) and
   required the runtime hash to agree with it. Two calls now start at
   the same bucket for the same key model. The old return type `usize`
   said nothing about that. Distinct models that compare equal still
   need a separate equal-hashes law for a more general theorem.
2. The [model](src/lib.prvb#L73-L131) numbers a slot `i` by `i` if
   it's at or after home and by `n + i` otherwise. The ranks in the
   example are 2, 3, 4 in visit order. Using unbounded `Nat` kept the
   wraparound reasoning linear without adding machine overflow checks.
3. [probe](src/lib.prvb#L208-L406) proves that all lower ranks can be
   skipped. When it saves a tombstone it saves that shorter proof too.
   This matters when the search completes a circuit and **then** goes
   back to write an earlier slot. `written` proves the new cell's contents.
   `kept` proves that every cell along the earlier path is unchanged.
   Together these establish `visible(slots, key, value)`.
4. [resolve and stop](src/probe_order.prvb) compare the rank of any
   visible witness with the rank where lookup stops. An earlier witness
   contradicts the skipped prefix. A later one would have to skip the
   stop itself. At equal ranks the indices coincide and we can read off
   the value. After a complete circuit there is no remaining rank.

### Can the implementation dodge the theorem?

I tried returning `Err` on every nonempty table. The successful-write
theorem still checked, and the tests failed. So I added a second use of
the same prefix proof. Until we see a tombstone, every skipped cell has
to be **live** and unequal. Only finishing a circuit with that stronger
fact permits failure. Now the same edit gets P0312.

The [second client](tests/map.prvb#L223-L239) takes evidence of any one
tombstone. That's enough to contradict `full_for` in the error arm and
prove the unconditional result `answer === Some(value)`. No assertion or
abort permission is involved. I tried both updating a duplicate across
zero and inserting a missing key after scanning the whole table.

| Edit in a scratch copy | What happened |
|---|---|
| Return `None` from every `get` | Checked with membership alone. P0312 at the new return. |
| Start at zero, or save slot zero instead of the tombstone | P0200 at the home equality or saved prefix respectively. |
| Wrap to slot 1 | P0312 at the cursor invariant. |
| Replace just the success guarantee of `insert` with `true` | The library checked. The client failed at `reads` with P0312. |
| Weaken the conclusion of `reads` to `true` | The library checked. The client got P0200 at the same line. |
| Delete to `Empty` | Still checked. Two tests failed. |

This last result is the boundary I'd tackle next. The proof says what
happens to the key just written. It doesn't preserve a second key's
visibility across an update, deletion or growth. Nor does it guarantee
the returned old value was the first hit. Those need their own contracts.

Two other edits passed both verification and all eight tests. I rebuilt
the result of `get` by matching on `old` and returning each variant
explicitly. I also tried remembering the last tombstone instead of the
first, updating the saved prefix at each one. The second edit can change
the physical layout. The read-after-write proof and its client worked
unchanged because **any** reachable tombstone is good enough for this law.

### Where I spent the effort

The library grew from 285 to 832 formatted lines, counting comments and
the [proof module](src/probe_order.prvb). The extra 547 lines buy the
round trip **and** the failure guarantee. I would pay this cost in one
shared map implementation. I wouldn't want to repeat it in clients.

- **Quantified postconditions.** A bare `prove!(answer === Some(value))`
  failed with P0312. So did `g.search(names!())` in that client. Binding
  the proof with `#` and instantiating it worked. A diagnostic suggesting
  the matching `forall` and its missing argument would have saved more
  time than another search tactic.
- **Transporting equalities.** Even with equal hashes and equal lengths
  in scope, proving equality of the remainders took two `congr` calls
  and `trans`. I repeatedly used `subst` to move a prefix proof between
  equal endpoints. A reusable congruence lemma for `%` and a way to
  substitute inside an existing proof's type would help. The existing
  `written` and `kept` lemmas were exactly what I wanted for slices.
- **Packaging the invariant.** I wanted a single-constructor `prop` so
  I could name the parts of the witness when unpacking it. The reduced
  example below gets P0300. I used a `logic fn` returning `Prop` with
  an existential instead. The cost shows up in `resolve`, where I have
  to restate the type of the evidence before applying it. Supporting
  the trait bound here would remove a reason to avoid the simpler form.

```proverb
use std::logical::ModelOf;

pub trait Key: Eq {
    logic fn hash_code(key: ModelOf<Self>) -> Nat;
}

pub prop Seen<K: Copy + Key>(key: ModelOf<K>) {
    Here => { true }
}
```

### Packaging the probe witness

I retried the reduced case with [#973](https://github.com/nikhilgarg28/proverb/pull/973)
and then changed the **full map** in a [separate patch](visible.patch).
The public predicate `visible` keeps the same signature and stays opaque.
Its body names a private proposition. Making that proposition public would
expose the private `prefix` and `rank` helpers.

```proverb
prop Visible<K: Copy + Key, V: Copy>(
    xs: List<Snap<Slot<K, V>>>,
    key: ModelOf<K>,
    value: ModelOf<V>,
) {
    At(i: Nat) => {
        (b: i < length(xs))
            && prefix<K, V>(xs, key, true, rank<K>(key, length(xs), i))
            && Slot<K, V>::model(read_at(xs, i, b)) === Slot::Live(key, value)
    }
}
```

In `resolve`, `subst` converts the public predicate into its private form.
The new pattern binds all four parts at once.

```proverb
let Visible::At(j) @ (b, prev, placed) =
    subst(
        prove!(visible<K, V>(xs, key, v) === unfold!(visible<K, V>(xs, key, v))),
        |p: Prop| p,
        h,
    );
```

I now have the index, its bound, the earlier probes and the exact pair.
Previously I had to restate a quantified claim, apply it to the bound and
ask for the two components separately. The patch also uses this pattern
when proving that a write preserves other keys. It still needs an explicit
conversion across the opaque predicate. At first the compiler warned that `Visible` was
unused when only the arm used the import. Removing the import then made
the arm fail to resolve. [The resolver fix](https://github.com/nikhilgarg28/proverb/commit/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8)
counts that use. The original version checked with `--deny-warnings`.

The [driver tests](https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/compiler/crates/driver/tests/build_commands.rs#L15122) check construction and elimination across
packages, including edits to the constructor condition. Replacing a live
slot premise with an empty slot fails with P0312. The helper call matters.
`Key` inherits `Eq` and `PartialEq`, and `rank` needs that evidence too.

All nine runtime tests passed with the patch. So did the client proof
for repeated updates. In `show_visible`, changing `Visible::At(i)` to
`Visible::At(i + 1)` while keeping the old evidence failed with P0312.
This checks the connection to the chosen slot. It leaves the existing
limitations on deletion and growth unchanged.

The current patch gives the witness an explicit type in `show_visible`
before using `subst` to close the predicate. All ten tests pass with and
without the patch. To try it, start at the repository root with a clean
copy of the example and the matching driver on the path.

```sh
git apply examples/hashmap/visible.patch
cd examples/hashmap
proverb check --lib --deny-warnings --verify-incremental
proverb test --json
```

### What it cost to check and run

I alternated the order of ten pairs of fresh single-threaded binary
checks of `05946429a` and `38e6d8a37` on the same host. The median went
from **260.67 to 511.25 ms**. All ten pairs were slower, with a median
within-pair increase of 275.10 ms. The largest changes in stage medians
were `chapter13-check` (63.7 to 250.6 ms) and `chapter13-frontend`
(29.5 to 110.7 ms).

In a separate `python3 examples/bench.py hashmap --samples 10 --json`
run at `38e6d8a37`, the medians were 490.88 ms to check, 541.38 ms to
build in development, 499.77 ms to rebuild and 621.95 ms for release.
Every rebuild reused all 31 typed bodies and still spent a median
224.23 ms in `chapter13-check`. All 40 compiler samples and ten checked
batches succeeded. Runtime was 5.39 µs per call.

In ten alternating pairs of 16,384 calls per version the medians were
4.99 and 5.13 µs. I moved the step increment before the slot match so
each branch could update its proof for the next count. The only change
in the release disassembly was the position of that increment. Moving
it in the old source made the two 2,873-byte `.text` sections identical.
I wouldn't attribute the small timing difference to proof execution.

## First attempt with membership alone

I tried to use the map from a client that had just inserted a pair.
There are two facts I'd like to use after that call.

1. The pair exists in the table.
2. Looking up the key will return exactly the value I inserted.

I initially got the first. The [model](src/lib.prvb) defines `contains` as the
existence of a live slot with an equivalent key and the specified value.
It says nothing about which bucket to start at or which path to probe.
This made the same predicate useful across the public API.

- Successful insertion establishes membership in the new table. A returned
  old value belonged to the old table. Failure keeps the table and returns
  the input pair.
- A lookup hit or a removed value proves membership before the call.
  A failed removal leaves the table unchanged.

The [client](tests/map.prvb) calls a function that **requires** membership
after both insert and lookup. No runtime scan or assertion supplies the
evidence. But replacing `assert(v == value)` with `prove!(v === value)`
in that same client got P0312. Both pairs could exist. Also, `None`
from lookup made no claim at all in that version. That was the point
at which I started looking for a stronger model.

### What changed under edits

Reversing the branch to accept unequal keys failed at the membership
witness. Writing `Deleted` instead of the input pair failed at the
post-write equality. Trying to grow 16 slots into 16 failed at the call.

Even `key == k` in place of `k == key` got P0312. I could supply the
missing direction with one explicit use of the symmetry law in the
last argument of `witness`.

```proverb
<ModelOf<K> as PartialEquiv>::symm(model!(key), model!(k), _)
```

The most revealing bug was deleting to `Empty` instead of `Deleted`.
That checks. It hides later keys in the same cluster, but every lookup
that still succeeds tells the truth. Both `collision_across_zero` and
the linear reference caught it. All six original tests passed on the
membership version. Checking all 17 keys after **each** operation was worth more
than comparing just the final contents.

### Keeping the slots private

I tried the const-generic wrapper again with the [full-slice change](https://github.com/nikhilgarg28/proverb/pull/973)
at `ec9eb3097`. The [storage patch](storage.patch) adds a `Map` with a private
array and an external test. Apply it at the root, then run
`proverb test --test map --verify-incremental -j 1` in `examples/hashmap`.

The missing bridge from the field to its capacity turned out to be one line.

```text
prove!(length(snapshots(snap!(self.slots[..]))) === N);
```

I checked what was actually new by reducing the example to the field
and the capacity method. On `6537054ed` this already checked, including
with `--verify-incremental`.

```proverb
use std::logical::{snapshots, length};

pub struct Fixed<T: Copy, const N: usize> {
    slots: [T; N],
}

impl<T: Copy, const N: usize> Fixed<T, N> {
    pub fn capacity(&self) -> (n: usize) gives(@(n === N)) {
        let slots = &self.slots.as_slice();
        prove!(length(snapshots(snap!(slots))) === N);
        slots.len()
    }
}
```

Changing just the claim to `N + 1` failed with P0312. The return still
checked without the intermediate claim. Replacing the capacity method
in the full patch with this version left P0300 at
`snap!(self.slots[..])` in the `None` arm of `put_and_get`'s contract.
Replacing that arm with `true` let the library check, but would let it
report failure on a table with room. That is why the actual patch
keeps the original-state guarantee.

I also tried the [generic borrowing API](https://github.com/nikhilgarg28/proverb/pull/941)
as included in [#943 at `24a5f198d`](https://github.com/nikhilgarg28/proverb/pull/943).
The two `as_slice()` successes and the `N + 1` failure repeated. I replaced
the borrow with `let slots = &self.slots.borrow();` and imported
`std::borrow::Borrow`. I also tried `BorrowMut`, `&mut self` and
`let slots = &mut self.slots.borrow_mut();`. Both lost the length proof.
Even without the intermediate claim I got P0312 at the return.

The [array implementation](https://github.com/nikhilgarg28/proverb/blob/24a5f198d/std/borrow.prvb#L98)
defines `view(x)` as `x`. The wrapper knows the result agrees with
`view`, but could not prove `length(<[T; N] as Borrow<[T]>>::view(self.slots)) === N`.
Trying to open that body from `Fixed` gave P0250. For this client I'd
keep `as_slice()`. A reusable alternative would be a public length lemma
proved where the implementation can open its view. The full wrapper
still hit P0300 at the slice capture on #943.

I could keep using the original slice operations inside the wrapper.
`put_and_get` tries to insert, then reads back the key on success. The
insert supplies visibility for that key. The read supplies a quantified
proof called `reads`. Applying `reads(model!(value), _)` proves that the
lookup returned `Some(value)`. I had to match the result explicitly to
discharge the public contract. The missing-key arm is unreachable after
a successful write. The wrapper can return `None` only when every slot
in the **original** table held a different key. This covers an overwrite
even in a one-slot table.

The eight tests in `map.prvb` passed, including inserting 17, replacing
it with 23 and refusing a different key. I changed one thing at a time.

| Change | Result |
|---|---|
| Require length `N + 1` | P0312 at the length claim |
| Insert a different argument and try to prove the original result | P0200 at `reads` |
| Return `None` on a hit | P0312 at the return |
| Access `table.slots` from the external client | P0204 at the field |
| Expect the old value 17 after the overwrite | Only `private_capacity` failed at runtime |

Restoring the files passed again. This hides storage from ordinary callers.
The failure contract still mentions the field. A library could publish an
opaque fullness predicate and a theorem about it to avoid coupling proofs
to the representation. This experiment leaves the public spec in the main
example unchanged.

### Practical costs

I first put the slots inside a const-generic struct. I got as far as a
working map, then struggled to connect the length of the array field's
logical list to its capacity. The standard library uses
`element_snapshots` and `snapshot_size` internally. They aren't available
to this client. With a slice I could use public `snapshots` and
`written`, lift equality through `Slot::model` with `congr`, and package
the index as an existential witness. This worked, at a price. Clients
now see slots and must preserve their layout between calls.

The generic key and value types felt familiar. The [hash module](../../std/hash.prvb)
is still a placeholder, so I defined `Key`. I also couldn't give the
benchmark's defined `extern fn` a `Heap` requirement for a growing
`Vec`. Explicit growth to a larger inline array worked. The type checker
discharged the capacity inequality at both call sites.

### Reduced cases

A Rust-style `?` in this library got P0300 at the question mark.
An explicit `match` with an early return checked.

```proverb
pub struct Bag<K: Copy, V: Copy, const N: usize> { xs: [(K,V); N] }
impl<K: Copy + Eq, V: Copy, const N: usize> Bag<K, V, N> {
    fn index(&self, _key: K) -> (r: Option<usize>)
        gives(@(match r { Some(i) => i < N, None => true }))
    { None }
    pub fn get(&self, key: K) -> Option<V> {
        let i = self.index(key)?;
        let (_, v) = self.xs[i];
        Some(v)
    }
}
```

The first zero-capacity test hit a compiler bug. Both `check` and `build`
reported P0900, “repetition requires a positive length”, on this binary.

```proverb
fn fill<const N: usize>() -> [u8; N] { [0u8; N] }
fn main() -> u32 {
    let a = fill<0>();
    a.len() as u32
}
```

I constrained `new` to positive capacities. The empty-slice test still
runs against an explicitly typed `[]`.

### Retesting the reductions

Even `Some(0usize)?` failed with an unrelated `K: Eq` in scope. The
compiler got stuck resolving `Try` before it could use the index fact.
With [#966](https://github.com/nikhilgarg28/proverb/pull/966) the program
above checks. I also tried an index method that returns `Some(i)` when
`i < N`. Both the hit and miss ran. Removing the guarantee brought back
a bounds error at `self.xs[i]`, exactly where I wanted it.

With [#965](https://github.com/nikhilgarg28/proverb/pull/965) I tested
lengths zero and two in one program. Making the initializer increment
a counter caught a subtle requirement. It must run once even at length
zero. C, Cranelift and LLVM all gave the expected counts.

## Moving both inputs of a remainder

The [probe patch](congr2.patch) uses
[`congr2` in #973](https://github.com/nikhilgarg28/proverb/pull/973)
at `ead7a99fe`. The logical hash and capacity each have an equality to
the value used at runtime. Writing
`congr2(sym(hash_eq), size, |h: Nat, d: Nat| h % d)` moves both at
once. This replaced two uses of `congr` and a `trans` without a special
lemma about remainder. Reversing the operands failed at `home_eq`
(P0200). The repaired library passed incremental verification and
the integration targets ran eight map tests and one update test.

I also replaced `reads(v, hit)` in `read_after_write` with
`prove!(r === Some(v))`. P0312 suggested applying a quantified fact
to `v` and supplying one more argument. An explicit `g.check()` named
`reads` too. The missing argument is the visibility proof for this
key and value. The hint helped me find the application without making
the checker try every possible instantiation.

## Inferring the length of a snapshot

The [lookup](src/lib.prvb#L253) captures the slots before probing. On the
first [projection build](https://github.com/nikhilgarg28/proverb/pull/993)
I could prove an equation about the length and still get P0203 when I
named the very same length one line earlier.

```proverb
let xs = snapshots<Slot<K, V>>(snap!(slots));
let n = xs.len();
let size: @(n === slots.len()) = _;
```

The checker saw a proof annotation on the last line. On the second line
it began in a runtime function with no annotation to say which kind of
method to look for. The type of `xs` already answers that question.
Using it fixed the three failures in the map. The full library checked
with the replacement. In a small [control](https://github.com/nikhilgarg28/proverb/blob/codex/build-project/compiler/crates/driver/tests/logical_slice_view.prvb),
the length of the captured slice and the length of the explicit list
agree. Adding one to the claimed length still fails with P0312.

## Timings

In the [shared run](../PROGRAMS.md#measurements) the median check was
211.59 ms, development build 236.99 ms, unchanged rebuild 224.31 ms,
and release build 330.11 ms. All 13 typed bodies were reused on every
rebuild. The colliding workload took 5.53 µs per call over batches of
16,384.

I repeated the runtime measurement in ten alternating pairs, changing
only the key stride from 64 to 1. The same operations and expected
checksums took 5.14 µs clustered and 0.90 µs spread out. Probe order
made a much larger difference than I could have learned from a single
throughput number.

## Repeating the experiment

Run `python3 examples/check_scenarios.py --mutations --package hashmap`
from the repository root. All three omissions failed at their goals. The
[runner](../check_scenarios.py) distinguishes the rejected empty slot
from the verified no-op at slot zero. The latter fails the independent
collision test.

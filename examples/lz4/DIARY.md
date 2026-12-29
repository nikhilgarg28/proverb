# 01 · LZ4 diary

## A spec for an actual round trip

I chose the largest literal-only payload that needs no extension byte.
The [spec](src/spec.prvb) covers **every** byte string of length 0–14.
Give the encoder exactly one extra byte and the decoder room for the
original. The [completed scenario](src/impl.prvb#L158) uses both operations,
proves the returned length and compares the entire output prefix with
the original in logic. `unpack` calls the existing general decoder.
A decoder that returned `None` on one of these blocks would break its proof.

I first tried to write the theorem with `&[u8]` arguments and
`input.len()`. The compiler reported P0300 for the runtime value in the
logic body. I ended up with a public `Payload` relation over byte snapshots.
It pins every payload byte to its position after the header. Destructuring
two such proofs for the same block reduces the theorem to transitivity.
It also fixes the on-wire data independently of agreement between the
encoder and decoder.

Bare `prove!` handled the length. For the bytes it failed with P0312.
Once I stated the theorem with the encoder's original length and the
decoder's returned length as separate expressions, Proverb filled in
all four proof arguments at the call. Replacing the copied byte with
zero failed at the loop invariant. Claiming every output byte was zero
failed at the theorem application. Both gave P0200.

The [external tests](tests/blocks.prvb#L130) use the theorem, run both
endpoints and demonstrate why the converse fails for general LZ4.
An 11-byte block with a back-reference and a 15-byte literal block both
decode to the same 14 bytes. This first encoder covered only short literals.
The [extension](#a-round-trip-for-every-literal-length) covers the remaining lengths.

All ten tests passed in development and release. In three samples
of the [existing benchmark](README.md#work-per-call), the median fresh
check took 1,177.79 ms and the release workload took 1.37 µs per call.
These figures cover the package with the new API. The runtime driver
still exercises the original workload.

## What can a caller prove about the whole block?

The most satisfying proof here is about a byte the decoder never
checks separately. **If a successful decode writes anything, the last output byte
comes from the last input byte.** It's a consequence of the block format.
I proved [`last_literal`](src/block.prvb#L245-L282) separately, using
only the new `Decoded` guarantee. A [client](tests/blocks.prvb#L4-L23)
applies it to actual slice indices, before comparing against the test
oracle.

That one byte is a way to check how well the model composes. The public
[decode](src/lib.prvb#L192) contract covers **every** successful block.

- [RunLength](src/block.prvb#L7-L29) ties the two nibbles to the lengths.
  A run of 255s needs a terminating byte, including zero when the length
  is exactly 15. A match adds four.
- [Literals and Backref](src/block.prvb#L30-L126) account for the input
  consumed and output produced. Each literal step writes the corresponding
  input byte. Each match uses the two actual offset bytes in little-endian
  order. This is where the earlier history and overlap proofs finally pay off.
- [Sequences and Decoded](src/block.prvb#L127-L162) chain those steps from
  input and output position zero to the end of the input and the returned
  size. After a match the decoder owes at least five final literals and a
  combined last match and tail of at least twelve bytes.

To prove the last-byte law I took apart the final run. If it follows a
match, the five-byte minimum rules out an empty run. Otherwise all the
output is literal, so a nonempty result rules it out too. I then needed
one reusable lemma, `literal_at`. It walks the copy proof backwards to the
write that produced an arbitrary byte, using `kept` to step over newer
writes. Proverb checked that recursion decreases. I didn't need another
loop at runtime.

### When must decoding succeed?

A successful-result theorem alone would let a decoder reject everything.
I chose a family of blocks I could describe independently in a caller.
If the high nibble is below 15, exactly that many bytes follow the token
and there's room, [the original unpack client](https://github.com/nikhilgarg28/proverb/blob/8f50dfc4cbef22ca42c221e90bd1b642aaf526a2/crucible/lz4/tests/blocks.prvb#L121-L169)
had this result. The [current wrapper](src/impl.prvb#L83-L138) packages the
byte equalities in `Payload`.

```proverb
gives(
    @(size + 1 === input.len()),
    @(size <= final!(out).len()),
    @(forall |j: Nat| j < size ==> final!(out)[j] === input[1 + j]),
)
```

No runtime equality check or abort permission. This includes a zero-byte
payload. The surprisingly useful invariant was that if the original block
is `Plain`, we're still at the first token. Once the first run ends before
the input does, I can rule out `Plain` for every later error path.

I tested the boundary in scratch copies.

| Change | Result |
|---|---|
| Write zero for every literal | P0312 at the copy step. This passed the earlier proof. |
| Swap the offset bytes or mask the match nibble with 7 | P0312. The mask diagnostic pointed to the whole decoder. |
| Allow a five-byte tail after a four-byte match | P0312 at `tail_required`. |
| Reject every nonempty input | P0312 at the early return. |
| Reject all blocks that need a match | Checked. `extended_match` and `overlapping_match_and_exact_fit` failed. |
| Read from `start - distance + i` | Checked and all eight tests passed. |

I tried the mask mutation again with the [diagnostic test](https://github.com/nikhilgarg28/proverb/pull/973/commits/96fa42c2a2d49c8ac52656a46a7ce8353a0322d3)
in #973. It now points to the failed `_` at 433:39 and shows both
`let low = token & 7` and the claim `low === (t & 15)`. After inserting
a line, text and JSON reported 434:39. The original diagnostic pointed
at the declaration on line 192. Both compilers rejected the change.

I have a proof of what success means, plus a sufficient condition for
success. Completeness for compressed blocks, termination of the executable
decoder, and the contents of unused output space remain outside the proof.
The relation is my transcription of the format. I still want the 21
independent liblz4 cases, which all passed.

### Where the language helped and got in the way

The standard library's `written` and `kept` lemmas let me prove a fact
about the returned buffer even though I built the model one write at a
time. I had to repeat the quantified type almost verbatim
in `unpack` to use its proof. Saving the initial output length in a name
mattered. Applying the implication with the current length got P0200 even
though the two lengths were provably equal. Help instantiating a returned
proof and rewriting its arguments would make the client considerably smaller.

I also tried to use a guarantee bound by `#` after matching on the returned
option. P0300 said a proof of a fact returned by the call wasn't supported
there. Giving the fact a typed local name before the match worked. One
unsuccessful check took over a minute and only identified the declaration
of `decode`. Factoring out match length and the terminal rule gave the
checker much smaller contexts and made the tail error local.

A different P0300 only appeared when building. This reduced program passes
`proverb check` and fails `proverb build`. The declaration in `std/prim.prvb`
has a contract and a pending body.

```proverb
fn main() -> u32 {
    match 3usize.checked_add(4) {
        Some(n) => n as u32,
        None => 0,
    }
}
```

I used `overflowing_add` in `decode` and proved the exact sum on success.
An early warning for reachable pending bodies would have saved a false start.

I retested signed and unsigned boundaries with the implementation in
[#963](https://github.com/nikhilgarg28/proverb/pull/963). These now run
on C, Cranelift and LLVM. A separate experiment with
[#964](https://github.com/nikhilgarg28/proverb/pull/964) made the failed
round-trip proof show `out[x20] === input[x20]`. I can tell the two
buffers apart now. I still have to work out what `x20` stands for.


### Checking addition at both pointer widths

The checked addition experiment exposed a cross-target issue after
I adopted the unsigned comparison in [#893](https://github.com/nikhilgarg28/proverb/pull/893).
A normal host build could run all the examples while the
[32-bit check](https://github.com/nikhilgarg28/proverb/actions/runs/52433835843/job/162199909898)
rejected the generated `18446744073709551615usize` in the same source.
It added an unrelated P0207 to seven tests. The compiler can check one
resolved package under more than one target, so regenerating the source
for the host alone was insufficient.

The fix in [#973](https://github.com/nikhilgarg28/proverb/pull/973)
uses `self.overflowing_add(b)` and returns `None` if its overflow bit
is set. On the other arm the operation's contract justifies `self + b`.
The [pointer-width test](https://github.com/nikhilgarg28/proverb/blob/a3231ae9c/compiler/crates/types/tests/type_decisions.rs#L34)
again reports exactly the intended errors on each target. The
[executable test](https://github.com/nikhilgarg28/proverb/blob/a3231ae9c/compiler/crates/driver/tests/chapter13_runs.rs#L92)
now checks adding zero and one to `usize::MAX` as well.

### Finding a pending body before linking

After [#973](https://github.com/nikhilgarg28/proverb/pull/973) supplied
`checked_add`, I tried a different method with a pending implementation.

```proverb
fn helper() { let _answer = 2i32.checked_sub(1i32); }
fn main() { helper(); }
```

`proverb check` now reports W0007 on the call and shows the corresponding
declaration in `std/prim.prvb`. With `--deny-warnings` it fails. If I
remove the call to `helper` or remove `main` entirely, the same helper
still checks even with warnings denied. I can keep experimenting with
a signature and find out as soon as the executable would need its body.
The driver tests also move the call between lines, check JSON after
the edit and confirm that `build` still rejects the reachable case.

### Which length proofs can go away?

I tried [RFC 0176's implementation at `24a5f198d`](https://github.com/nikhilgarg28/proverb/pull/943)
against `6537054ed`. A store loop with `n <= buf.len()` and `while i < n`
no longer needed a manually carried length proof. Changing the guard
to `i <= n` still failed at `buf[i]` on both compilers. A caller could
also recover the length after a mutable call with no length guarantee.

For the real [overlapping copy](src/lib.prvb#L77-L160), delete
`let mut same: @(capacity === output.len()) = _;` and its assignment
inside **only** `expand`. Run `proverb check --lib --threads 1` here.
On main the isolated loop failed at `output[at - distance]`. On #943
both the isolated loop and the library checked. Replacing
`output[at] = byte` with `output[at] = 0` still failed with P0200.
I could remove two lines of bookkeeping and keep the byte-level claim.

Two other edits had different outcomes.

- Delete the first result of `expand`'s `gives` and the corresponding
  proof in its return and caller. Both drivers reported P0312 **in the
  next guarantee** at `final!(output)[j]`. The read needs an in-bounds
  proof while checking the signature, before the body or caller can
  benefit from the length fact.
- Delete the decoder's `same` and its two assignments. The debug driver
  exceeded 130 CPU seconds. The release driver eventually gave P0312
  at the declaration of `decode`. The arithmetic solver hit its limit of
  three splits. This took 155 seconds of wall time with the original
  `expand` and 187 seconds with its witness removed too.

I could replace **both mutable witnesses** and all three updates with
one local fact just after the literal loop and before `let all`.

```proverb
let _same: @(capacity === output.len()) = _;
```

Apply [the patch](extent.patch) at the repo root with
`git apply examples/lz4/extent.patch`. Run the library check above
and `proverb test --verify-incremental` on #943. I left the original
program usable on main. The signature and byte guarantees are identical.

| Library check with one worker | Elapsed | Typed bodies reused |
|---|---:|---:|
| Original, fresh | 2.46 s | 0/11 |
| Original, unchanged | 2.41 s | 11/11 |
| After applying the patch | 2.58 s | 9/11 |
| Patched, unchanged | 2.81 s | 11/11 |

These are single observations on a shared machine. All ten tests passed.
The two `build --bin lz4 --emit c` outputs matched in all 68,929 bytes.
Writing zero instead of the literal failed at `Copied::Byte` with P0312.
Writing zero in the match loop instead gave P0200 at `prefix`. Both
rejections and the restored source agreed with fresh checking. The
remaining difficulty was finding where to state the fact. The slow
failure pointed at a function that spans hundreds of lines.

### Runtime and checking cost

A small refactor to help the checker made a big difference to generated
code. At `a5e1ade90` I had a helper returning an `Option` for the match
length. The first paired run went from 1.39 to 2.14 µs per page. In the
disassembly the scalar copy loop advanced by one byte per iteration
where LLVM had previously unrolled it to four. I tried returning a
`(count, overflow)` pair and keeping the addition inline. Both restored
the original machine code. I kept the inline version with the same proof.

From `4f1d21699` to `4c33d2e17` the formatted library grew from 214 to
767 lines including comments. I ran ten pairs of fresh single-threaded
checks on the same host, alternating which revision ran first. Medians
were **244.21 and 600.96 ms**. All ten pairs were slower, with a median
within-pair increase of 363.23 ms. The largest change in stage medians was
in `chapter13-check` (97 to 331 ms).

Ten alternating pairs of release batches of 32,768 pages gave medians of
1.50 and 1.48 µs per page. The linked harnesses had identical 1,894-byte
`.text` sections. I'd treat the small timing difference as noise.

The separate ten-sample `bench.py` run at `4c33d2e17` gave 483 ms to check,
709 ms to build in development, 517 ms to rebuild, 624 ms for release
and 1.45 µs per page. All 40 compiler samples and ten batches succeeded.
Unchanged rebuilds reused all nine typed bodies and still spent a median
268 ms in the core checker.

## Reading the failed round trip

I replaced the proof block in `encode_then_decode` with `by search`
on [#973 at `e0a30a909`](https://github.com/nikhilgarg28/proverb/commit/e0a30a909ab92c259d608a514c598b2a76b80bd7).
The primary label now contains this goal in both text and JSON.

```proverb
forall |i: Nat| i < List::length(input) ==> out[i] === input[i]
```

That is enough to find the two buffer facts and instantiate them at
the same index. Restoring the proof passed `check --lib --verify-incremental`.
The driver test `strategy_errors_name_current_values_read_in_the_goal`
also checks two binders, an `intro` step and a branch fact about a
second result. I particularly wanted the mutation control. A post-call
goal `n < 5` used to fail next to the apparently identical fact `n < 5`.
The notes now distinguish `n (earlier) < 5` from the current `n < 15`.

## First pass at `86134d5af`

I revisited the decoder at `7121e1c56`. I wanted to know whether a
successful check would notice if it produced the wrong page.

### The experiment that changed the contract

I changed the match loop to write zero instead of the history byte.
It checked. Both `extended_match` and `overlapping_match_and_exact_fit`
aborted. Removing the zero-distance guard, on the other hand, got P0312
at the call to `expand`. The original proof knew enough to keep the copy
inside the buffer, even when the copy itself was useless.

I strengthened [`expand`](src/lib.prvb) with two facts about the **final**
buffer. Everything before `start` is unchanged. For every destination in
the match, its byte equals the one `distance` positions earlier. These
facts work together. Without the first, filling both the history and the
match with zero would satisfy the second. Looking at the final buffer
also handles overlap. For distance two, the third new byte must equal
the first new byte.

The zero-producing loop now gets P0312. So does reading from `at - 1`
regardless of distance. The proof survived replacing `at - distance`
with `start - distance + i` and rewriting the guard as
`!(distance > 0 && distance <= written)`.

### What it cost to write

The interesting part of the executable loop is still one read and one
write. The hard part was carrying a fact about **two** older positions
through the next write. Search failed even with the two `modified_at`
facts in scope. I had to save the previous invariant, use `kept` once
per position, turn snapshot equality into byte equality with `congr`,
then chain those equalities with `trans`. The result is precise and
local, but expensive to read. A reusable lemma for preservation of a
relation between two earlier elements would help here.

Coming from Rust, I tried `*pos += 1`. P0206 explained exactly why
`pos += 1` is right. A parameter taken by `&mut` is already the place.
Deleting the loop's length invariant also cost me a bounds proof on the
first read, despite the slice having no resizing operation.

### What still needed tests

The public `decode` contract then promised length and bounds. It said
nothing about which blocks succeed or whether each literal came from
the right position. Zeroing the **literal** copy checked and failed
three tests. Requiring only five tail bytes for a short match got past
the checker too. The named `terminal_restrictions` test caught it.
The failure output was just an explicit abort, so keeping malformed
cases small helped. All seven client tests and all 21 liblz4-generated
byte comparisons passed at that point.

## Locating an assertion in a helper

I changed the second expected byte in
[`overlapping_match_and_exact_fit`](tests/blocks.prvb#L61) from 98 to 99.
The decoder was unchanged. On `6537054ed` I got the name of the test,
SIGABRT and `proverb: explicit abort`. I still had to decide which of
the assertions in `check` and the calling test had fired.

On [#973](https://github.com/nikhilgarg28/proverb/pull/973) at
`cbb140611` the same failure also printed this line.

```text
tests/blocks.prvb:28:9: assertion failed: assert(out[i] == expected[i])
```

The JSON event had the same location and expression. That was enough
to distinguish a content error from the size and sentinel checks.
It still takes a separate experiment to learn the failing index or byte.
Restoring 98 made the test pass.

The [driver test](https://github.com/nikhilgarg28/proverb/blob/cbb140611495bf4a010af38508860256d3a57987/compiler/crates/driver/tests/build_commands.rs#L3120)
exercises both branches of a generic helper and a predicate that flips a
bit. Moving the assertion down a line in a live session changed the
reported location with zero runtime instances lowered again. An explicit
`abort!()` had no assertion attached.

## Preserving history with RangeEq

The [patch](../ranges/lz4.patch) splits the problem at the start of an
overlapping match. For the prefix, `kept` proves one write preserves
each earlier byte. That gives `step` from the current buffer to its
previous version. `prefix = compose(step, history)` gets back to the
original. At exit I still needed to bridge `0 + j` to `j` and recover
a modeled byte from the exact pair produced by `at`.

The match itself can read a byte written by an earlier iteration.
Equating that whole interval to an original slice would be wrong.
I kept the recurrence in `done`. Writing zero failed even with a valid
history proof. Reusing `step` twice failed during inference (P0300),
then during proof checking (P0200) with the versions written out.
The [comparison](../ranges/README.md) passed all ten tests and kept
the emitted C unchanged.

## A smaller context for the copy proof

The [expensive hole](src/impl.prvb#L127) in `unpack` asks for the second
half of a conjunction. After the successful call to `decode`, I already
had the length and a proof for every copied byte. Repeating the type of
that conjunction on `let all = read(room)` did little for the later hole.
A call to a generic `right(all)` let me name the result, but using
`sym(copy(j, h, _, _))` then hit P0300 in the nested call.

How much can explicit arguments recover? I tried the
[small reproduction](https://github.com/nikhilgarg28/proverb/blob/a3231ae9c/issues/returned-proof-after-match.md)
on #973 at `a3231ae9c`. The call returns `h` proving
`forall |i: Nat| i === i`. Both `sym(h(0))` and `sym<Nat>(h(0))`
gave P0300. This version checked.

```proverb
prove!(0 === 0) by std::logical::sym<Nat, 0, 0>(h(0));
```

Changing only `h(0)` to `h(1)`, or only the goal to `0 === 1`, gave
P0200. The restored source passed with `--verify-incremental`.
In `unpack` I stated the type of `all` in full and wrote
`let copy = right(all);`. The same two short forms failed with P0300.
`sym<Nat, {out[j]}, {input[1 + j]}>(copy(j, h, _, _))` got past it,
but I still got P0312 on `let result: @Payload(...)`. This leaves
two distinct checks for [#974](https://github.com/nikhilgarg28/proverb/pull/974).

The [working patch](from_read.patch) gives one private logic function
the two snapshots, the count, the capacity bound and the decoder's
guarantee. Inside `from_read` the same hole has far fewer facts in
scope. The helper reverses the byte equality for `Payload`. The public
spec and the decoder are unchanged. I had to spell the copied range out
twice and use `u8::model(read_at(...))` in the helper. I would like the
shorter original proof to cost as little.

I compared whole-package checks so that moving work out of a timed
runtime body into a logic function still counted. With the release
driver at `ead7a99fe`, one worker on one pinned CPU, six pairs in
alternating order after building both versions gave these child CPU
times in ms. Every pair improved, although the machine was shared.

| Check | Original median | Helper median | Median paired change | Range of changes |
|---|---:|---:|---:|---:|
| Fresh | 1,522 | 1,016 | −384 | −694 to −189 |
| Unchanged | 1,706 | 1,151 | −326 | −810 to −167 |

Apply with `git apply examples/lz4/from_read.patch` in a clean copy.
All ten tests passed with `proverb test --verify-incremental` in
`examples/lz4`. Removing `sym` or changing the helper's reads of
`bytes[1 + j]` to `bytes[j]` each failed with P0312. The original
checked again after restoring the helper.

The benchmark calls only `decode`, so I also put this caller in
`src/main.prvb` on both sides. With
`proverb build --bin lz4 --emit c --threads 1 -o out.c`, both files
were identical (62,441 bytes).

```proverb
pub extern fn literal(seed: u32) -> u32 {
    let block = [0x30u8, 4, 5, 6];
    let mut out = [0u8; 3];
    let n = lz4::api::unpack(&block[..], &mut out[..]);
    (n as u32) ^ (out[0] as u32) ^ seed
}
```

## How much of the decoder proof can I omit?

I tried the [inference build](https://github.com/nikhilgarg28/proverb/pull/974)
on three progressively larger callers.

1. A function promises `forall |i: Nat| i === i` and I name that fact
   `h` at the call. I can now write `prove!(0 === 0) by sym(h(0))`.
   Replacing `h(0)` with `h(1)` fails with P0200 even though both
   equalities are true. The argument has to prove the specific claim.
2. A writer returns `Option<usize>`. Only `Some(n)` promises that the
   first `n` bytes were written. Inside the successful arm I can use
   `sym(copied(0, _, _))` after binding the quantified claim explicitly.
   Moving the assertion to `None`, writing the wrong byte or modifying
   the output after the call fails. If I name the entire conditional
   guarantee `copied` with `#` instead, the inferred call reported P0300
   on `87d6f734e`. Even with `sym<Nat>` the preceding direct application
   failed with P0312. The proof of a match needed a step to expose
   the proof for this arm.
3. In `unpack`, I gave `all` the size and copy guarantees together,
   then tried `let copy = right(all);`. The constructor's proof
   `|j, h| sym(copy(j, h, _, _))` reported P0300 on `87d6f734e`. With
   `sym<Nat>` the constructor failed at `Payload::Literals` with P0312.
   The example keeps the explicit quantified binding to work with main.

The second failure would be easy to misdiagnose as a missing type
argument. I would like the diagnostic to show the proposition at the
call and the proposition needed inside the arm. A [small regression
test](https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/compiler/crates/driver/tests/proof_arguments.prvb)
keeps that distinction independent of the full decoder.

### One hidden argument too many

I used the following lemma to test how much of the successful result
the compiler could recover from `all`.

```proverb-loose
logic fn right<p: Prop, q: Prop>(_both: @(p && q)) -> @q {
    prove!(q)
}
```

The bounds needed for `out[i]` and `input[1 + i]` made the difference.
The right operand of `p && q` may use `p` to discharge those obligations.
For this case the compiler represented it as `And p (p -> q)`. Asking
what `right(all)` proved exposed the extra premise to the caller.
That explains why specifying the type argument of `sym` didn't help.

I checked the diagnosis by adding a fifth argument to the copy proof.
With the captured values preserved, `copy(_, j, h, _, _)` worked. That
first underscore would require the programmer to know how the compiler
encoded a source conjunction. The draft instead supplies the first
conjunct from the same proof. Now the original four-argument call checks
inside `Payload::Literals`. Two checks of the modified LZ4 library with
`--verify-incremental --deny-warnings` passed and the warm check reused
all 12 typed bodies. In the reduced caller, changing the buffer after
binding `copy` or asking for the wrong byte still failed with P0200.
A premise explicitly written in the source still takes an argument.

### Using the same guarantee in both arms

On the inference draft I could remove the long local declaration of
`read` in `unpack`. The shape of the proof is now visible in the call.

```proverb-loose
let decoded # (_, read, _) = decode(&input, &mut out);
match decoded {
    None => std::ops::unreachable(read(room)),
    Some(size) => {
        let all: @(
            size + 1 === input.len()
                && forall |i: Nat|
                    i < size ==> i < out.len()
                        ==> 1 + i < input.len() ==> out[i] === input[1 + i]
        ) = read(room);
        let copy = right(all);
        // Use sym(copy(j, h, _, _)) in Payload::Literals.
    },
}
```

In `None`, `read` refutes the very condition that `room` proves. In
`Some(size)`, `read` turns `room` into the size equation and a proof for
each byte. The compiler takes the named proof along the constructor
equation about this result and checks the application. Taking the third
guarantee instead gave P0200 even with the correct fact in scope.

Both incremental verification passes agreed with fresh checking. The
first computed 12 typed bodies, the next reused all 12. All ten tests
passed, including the overlapping copy and two encodings of the same
payload.

At that point one line still did real work. With `let all = read(room);` the next
line reported P0200 at `right(all)`. The checker needs to distinguish an
internal guard from an implication I wrote. I recorded a [follow-up](https://github.com/nikhilgarg28/proverb/blob/codex/build-proof-arguments/issues/proof-argument-through-inferred-conjunction.md)
with both cases. This simplification preserves the existing contract
for short literal blocks. It does not extend the proof to all LZ4 blocks.

### Removing both intermediate proof types

On [#974 at `1582d2c86`](https://github.com/nikhilgarg28/proverb/commit/1582d2c86)
I tried the [short form](inferred.patch) again, this time on the decoder
with four guarantees. The second one is still the short literal case.

```proverb-loose
let decoded # (_, read, _, _) = decode(&input, &mut out);
match decoded {
    None => std::ops::unreachable(read(room)),
    Some(size) => {
        let all = read(room);
        let _size: @(size + 1 === input.len()) = _;
        let copy = right(all);
        // The byte proof in the constructor is now just
        // |j, h| std::logical::sym(copy(j, h, _, _)).
    },
}
```

The compiler keeps the written argument count from `decode`. When it
checks `right(all)` it can tell that a bounds premise was added
internally. A premise I actually wrote is still required, even if it
says exactly what the left side says. Adding such a premise in a
separate library broke the unchanged client. Supplying it fixed the
call. I also needed the inference to happen inside the constructor
closure. Only there can the compiler see the index `j` and its bound.

To repeat, apply `git apply examples/lz4/inferred.patch` on its own.
The library passed with warnings denied, a second check reused all
18 typed bodies and agreed with fresh verification, and all eleven
block tests passed with `--verify-incremental`. The claims still
describe the very same bytes. No proof of general match acceptance
follows from reducing the amount of proof text.

Another rough edge showed up in the [smaller test](https://github.com/nikhilgarg28/proverb/blob/codex/example-polish/issues/proof-closure-arithmetic.md).
Using `i + 0` in place of the index `i` gave P0300 even after writing
the type of the proof being applied. Writing `|i: Nat, lo|` fixed it.
Then `i + 1` failed at the intended proof obligation.
On [#973](https://github.com/nikhilgarg28/proverb/pull/973) at
`fdf11f82b` the unannotated closure works when its binding, function
result or constructor part supplies the quantifier. Changing an imported
domain to `Int` also invalidated the caller in the incremental test.
The checker reads the declared type without searching a proof body.

## Timings

In the [shared run](../PROGRAMS.md#measurements), ten fresh checks had a
median of 248.66 ms. A development build took 300.00 ms, its unchanged
rebuild 282.43 ms and a release build 334.67 ms. All five typed bodies
were reused every time. The rebuild still spent 95.67 ms in
`chapter13-check`. Decoding and summing a 4 KiB page took 1.32 µs
per call over batches of 32,768. The earlier README figures came from
another machine. The paired comparison is more informative about the
cost of the new proof.

## Repeating the experiment

Run `python3 examples/check_scenarios.py --mutations --package lz4`
from the repository root. On `6537054ed` the original passed and each
omitted proof failed at its goal. The [mutated program](../check_scenarios.py)
verified and `overlapping_match_and_exact_fit` failed.
Rejecting all blocks with a match violates the expected behavior even though the guarantee for short literal blocks still holds.

## A round trip for every literal length

The [short proof](#a-spec-for-an-actual-round-trip) stopped at 14
bytes. The [new client](tests/blocks.prvb#L190) covers the remaining
lengths, including arbitrarily many extension bytes within the slice
limits. The caller supplies a block of the exact encoded size and room
for the decoded data. It can write the following two claims without
an explicit proof.

```proverb-loose
encode_long(&input, &mut block);
let data = snapshots(snap!(input));
let n = unpack_long<data>(&block, &mut out);
prove!(n === input.len());
prove!(forall |i: Nat| i < input.len() ==> out[i] === input[i]);
```

`data` is a logical argument. The wrapper calls the existing decoder
with only the block and the destination. In the failure arm it derives
a contradiction. In the success arm it composes the decoder's byte
equations with the encoder's. The [scenario](src/spec.prvb#L100) and
its [completed copy](src/impl.prvb#L444) are identical. I like that a
public guarantee lets the client do this without naming a theorem.

My first postcondition quantified over `i < n`. Even with a separate
proof of `n === length(data)`, the last line failed with P0312. It
needed a local name for the quantified fact and a closure to apply it
at the new bound. Stating the bound as `i < length(data)` made both
clients work directly. This was the most useful change to the API.

### What the implementation had to prove

A final run of 270 bytes starts with `f0 ff 00`. The length is 15 from
the token, 255 from the extension, then zero to terminate. Losing the
zero makes the decoder eat the first payload byte. For length `n >= 15`
the header has `2 + floor((n - 15) / 255)` bytes. The caller already
knows the block length. I used two linear inequalities to bound the
number of full extension bytes instead of asking for a quotient lemma.
The price is three size premises in the [signature](src/spec.prvb#L67).

The encoder establishes the byte at each position in one forward pass.
[LongEncoding](src/spec.prvb#L54) fixes the token to 240, all extension
bytes, the exact payload offset and every literal. A pair of operations
that silently agreed on a different format would fail this contract.

The earlier [reader](src/lib.prvb#L24) could explain a successful result
but could decline valid runs. [Extended](src/extension.prvb) describes
the bytes independently of a successful parse. As the loop advances,
`n + 255 * start === nibble + 255 * pos` links the partial sum to the
cursor. A second fact keeps that cursor before the end of any matching
extension. Together they show that a count fitting inside the block
cannot overflow and that the terminating byte yields the exact count
and position. This bound suffices for a final literal run. A compressed
match can expand to much more than the input size.

The proof of success for [decode](src/lib.prvb#L267) then has to rule
out **every** early failure for a fitting long literal block, including
the minimum tail check after a match. Such a block finishes on the
first pass. Once we reach a match, the premise is impossible.
Leaving the new loop proof as `long_first = _` ran for 140 seconds
before I stopped it. Applying the contradiction with
`unreachable(no_long(at, count, h))` brought checking back to seconds.
I also tried to unpack the payload offset before the runtime match.
P0232 correctly prevented a computational result depending on a proof.
Moving that destructuring into each proof closure kept the witness
local and let the match return the actual length.

### Which mistakes survived

The [scenario runner](../check_scenarios.py) checks three different
failure modes.

* Refuse a length after the first 255. This checked at `6c704576e`.
  It now fails with P0312 at the refusal inside the reader.
* Keep the algorithm and the length guarantee. Remove the public byte
  guarantee and its return slot. The length claim still checks. The
  byte claim in `long_roundtrip` fails with P0312. The private loop
  proof cannot rescue a client of a weak signature.
* Refuse every compressed block requiring a match. This still verifies.
  The overlap test fails. The encoder emits only final literals, so
  the round trip says nothing about completeness on compressed input.

With sufficient room, a failed decode rules out every output of these
encoders. With too little space it can reject a perfectly good encoding.
The converse round trip also fails in general. A valid compressed block
and the literal encoding can decode to the same bytes.

### Checking and running the extension

All 11 tests passed in development and release. The latter also passed
`--verify-incremental`. Cases around 15, 270 and 525 check the extra
zero byte, a missing terminator, a short destination and an untouched
sentinel beyond the output. The [reference comparison](compare.py)
checked 21 blocks produced by liblz4 and ten independently constructed
literal blocks. The Proverb encoders had to produce those exact bytes
and liblz4 had to recover the original data.

I alternated four pairs of fresh and unchanged single-worker
`check --lib --deny-warnings` runs against `6c704576e` on the same
release compiler. Median child CPU time went from 2.61 to 2.52 seconds
fresh and from 2.40 to 2.61 seconds unchanged. Fresh baseline times
ranged from 1.54 to 3.25 seconds. This machine was too variable to
estimate the cost of the extra proof from those differences. All 17
typed bodies were reused on unchanged runs, up from 11.

The 4 KiB decode benchmark produced byte-identical release objects
and linked executables. Even so, the 15 alternating pairs of process
CPU measurements gave medians of 2.22 and 2.70 microseconds. The
identical code makes the noise clear. The generated C gained four
functions for the new encoder, wrapper and scenario. Removing those
functions and normalizing the two renumbered callees left the prior
output byte for byte. This benchmark measures the existing decoder.

I repeated the [length migration](../PLAN.md#3-validate-projections-structure-equality-and-lists)
on this version of the package. With the combined compiler draft,
converting 111 calls in the library and tests to `.len()` gave
identical `elab --lib --core` output for the library (21,658,979 bytes).
This includes the new proof that uses the input length in its bound.

# 51 · Borrowed archive diary

## What survives a successful read?

I wanted to open a byte buffer once, keep a directory of relative offsets
and let a different package read a record without repeating the validation
loop. A boolean alone left every lookup responsible for establishing
the same bounds.

[Validate](src/impl.prvb#L117) now keeps a proof about the prefix it has
seen. Each step either finds a bad range or extends the proof by one
entry. At the end the [handle](src/lib.prvb) carries a fact about *all*
entries. Validation also handles zero entries and zero-length ranges.
Checking an entry's representation (including the boolean and priority)
and checking endpoints against the body are separate passes.

The more interesting result is what an application can do with that
fact. [A client](tests/archive.prvb#L33) picks **any two** records starting
at the same offset. [The public contract](src/spec.prvb#L15) suffices to
prove that their bytes agree up to the end of the shorter one. It takes
no assumption about the values in the buffer. Both reads have to refer
to the same body in the proof. Equal-length buffers could have completely
different bytes.

Coming from Rust, I expected a lifetime to constrain how long I could
keep a reference. I also got to keep a fact about the contents. The
[client's own type](tests/archive.prvb#L215) has two bytes and the
invariant `low <= high`. Validation turns that comparison into evidence
that travels with the value. Dropping the checked field and its uses
made `high - low` fail with P0312. The compiler checks that subtraction
even though the schema and arithmetic live outside the archive package.

## Where the contracts stop

I changed one thing at a time in scratch copies. The checked cases used
the same contracts as the package.

| Change | Observed result |
|---|---|
| Ignore reversed ranges or omit the upper bound in `validate` | P0312 in the prefix step for either change |
| Cut `hi..hi` instead of `lo..hi` in `payload` | P0200 transporting the slice proof |
| Encode the high byte twice for the start | P0312 proving that the decoded start equals the argument |
| Return the body offset as the total size | P0312 at the writer guarantee |
| Clear byte zero on failure of the UTF-8 check | P0312 at the writer guarantee |
| Accept versions 0 through 2 | Verified. The `check_version` client failed |

The [scenario runner](../check_scenarios.py) reproduces the version
experiment and removes each of the two proof blocks separately. Both
omissions fail with P0312 at the intended claim. The disabled copy in
[the spec](src/spec.prvb#L81) is just the runner's template.

The version bug is possible because an archive carries facts about the
directory and the body length. Nothing in the result connects the header
back to the input. To prove a full round trip I would first define a
relation between the input bytes, decoded rows, title and body. The
reader and writer would both need to establish that relation.

Until then, a [hand-written oracle](tests/archive.prvb#L287) checks
5,120 cases on a 20-byte input. A surprising valid edit is changing the
directory end from 14 to 8. The one row disappears, its six bytes are
valid UTF-8, and the title grows. A test that assumes every modified
offset is invalid would reject a legal archive.

## Reduced compiler cases

These are standalone files for `proverb check case.prvb` on the
[RFC 0111 build](https://github.com/nikhilgarg28/proverb/commit/5a13be68c76833cbc39d58c9bcb639cf65bd3cf6).
The final case also needs `proverb build case.prvb`.

### Carry a proposition in a struct

Destructuring this value and returning its bytes gives P0300 about
dropping a value.

```proverb
use std::lifetime::{Ref, Lifetime};
use std::logical::length;
prop Fits(n: Nat) { Empty => { n === 0 } }
struct Blob<k: Lifetime> {
    bytes: Ref<k, [u8]>,
    ok: @Fits(length(bytes)),
}
fn take<k: Lifetime>(a: Blob<k>) -> Ref<k, [u8]> {
    let Blob { bytes, ok } = a;
    bytes
}
fn main() {}
```

With `Copy` a function that just returns `None` already hits P0907.
The compiler reports that its own checker rejected `core.check.move`.

```proverb
use std::lifetime::{Ref, Lifetime};
use std::logical::length;
prop Fits(n: Nat) { Empty => { n === 0 } }
#[derive(Copy)]
struct Blob<k: Lifetime> {
    bytes: Ref<k, [u8]>,
    ok: @Fits(length(bytes)),
}
fn empty<k: Lifetime>() -> Option<Blob<k>> { None }
fn main() {}
```

Both cases check after adding `logic fn fits(n: Nat) -> Prop { Fits(n) }`
and changing the field to `ok: @(fits(length(bytes)))`. The archive uses
the same workaround with `certified`. That adds two proofs to wrap and
unwrap the proposition with `unfold!`. It does not need an axiom.

### Inline a returned proof

Passing the proof directly to `subst` gets P0300 at `fits(_)`.

```proverb
use std::logical::subst;
prop Fits(n: Nat) { Empty => { n === 0 } }
fn check(n: usize) -> (ok: bool) gives(@(ok ==> Fits(n))) {
    if n == 0 {
        let done: @Fits(n) = Fits::Empty @ (_);
        let yes: @(true ==> Fits(n)) = |_yes| done;
        return true # (yes);
    }
    let no: @(false ==> Fits(n)) = |_h| unreachable(_);
    false # (no)
}
fn run(n: usize, m: usize) needs(same: @(n === m)) {
    let ok # (fits) = check(n);
    if ok {
        let moved: @Fits(m) = subst(same, |s: Nat| Fits(s), fits(_));
    }
}
fn main() {}
```

Binding `let good: @Fits(n) = fits(_);` and passing `good` instead checks.
[Open](src/impl.prvb#L63) has the same extra binding. A useful improvement
would be to propagate the expected proof type into the nested call.

### Borrow text as bytes

```proverb
fn size(s: &str) -> usize {
    let bytes = &s.view<[u8]>();
    bytes.len()
}
fn main() {}
```

This gets P0300 at the function body with “the compiler does not support
this type yet”. The writer takes title bytes and checks UTF-8 before
writing. In the other direction the reader can use `try_view<str>()`.

### Encode a little-endian word

```proverb
fn main() -> u32 {
    let word = (42u16).to_le_bytes();
    word[0] as u32
}
```

This passes `check`. Building gives P0300 because the library declaration
still has a pending body. [Little](src/impl.prvb#L250) splits the word by
division and remainder and proves that recombining the two bytes recovers
the original word.

## Edit and test experience

In a temporary package I ran `check --bin rkyv --threads 1` in a new
process each time. Wall times were 2.30 s from a fresh copy, 2.24 s
unchanged, 0.28 s to reject the inline edit above and 2.44 s after
restoring the binding. For the median fresh check below, the compiler
reported 1.81 s in `chapter13-check` out of 2.25 s total. This is where
I would start investigating the delay. These timings alone don't isolate
the cost of any particular proof.

Eight client tests passed in development and release. Each of the C,
Cranelift and LLVM backends also built and ran the self-checking executable
in both profiles. A separate 1,024-call harness run for each combination
gave the same checksum, 2,225,149,878,784.

## Initial measurements

Five samples from [the examples runner](../bench.py) with the
[workload](README.md#work-per-call) in `6283eba0` (package tree `214780a3`).
The release driver used Rust 1.101.0 on Linux x86-64,
Intel Xeon Platinum 8573C, with a warm standard library and one compiler
worker. Development used Cranelift and release used LLVM 23.

| Operation | Median | Range |
|---|---:|---:|
| Fresh check | 2,251 ms | 2,193–4,331 ms |
| Development build | 2,499 ms | 2,309–3,415 ms |
| Unchanged development rebuild | 2,332 ms | 2,249–2,490 ms |
| Release build | 2,602 ms | 2,489–5,715 ms |
| Release time per call | 0.999 µs | 0.927–1.139 µs |

The runtime includes writing and opening the archive plus 256 lookups.
Each batch of 16,384 calls returned 35,602,398,060,544. These are local
measurements of this format. There is no Rust comparison in this run.

## A codec for an application type

The first archive made the application responsible for constructing every
directory entry. I tried replacing that step with two independent users of
the library. [A handwritten client](tests/records.prvb) stores a map,
both variants of a sum and two links to the same vector. [A second
client](tests/derived.prvb) starts from three ordinary records. Its
[complete model file](tests/schema/model.prvb) has 24 lines. It includes
no wire offsets, validation loop or serialization code.

For fixed records the important function is
[round_trip](src/codec.prvb#L91). It composes three facts.

1. `archive` constructs a wire value whose logical interpretation is
   the original snapshot.
2. `serialize` produces exactly its bytes. Validity rules out the failure
   branch of `read`. Uniqueness of a valid read gives the same wire
   snapshot, even for data with a checked invariant.
3. `deserialize` agrees with the same logical interpretation. Substituting
   the wire equality yields the original application snapshot.

The [Ticket client](tests/derived.prvb#L72) receives that guarantee for
every input, including the nested point. A byte array supplies no
alignment for a typed borrow. The fixed-size reader also has a by-value
path for this reason. The zero-copy API tests the address.

### A different guarantee for variable data

I freed the source user after writing it, opened the bytes and took a
new user out of the loan. The owned result still had the expected ID,
name, friends, group and score. The compiler also checked the
[decoder contract](tests/schema/archived.prvb) against the borrowed
view. In particular the vector preserves the whole sequence. Allocation
identity and spare capacity play no part in that claim.

Would the same contract detect writing zero instead of the supplied ID?
It didn't. The decoder correctly returns the value in the archive. There
is still a gap between that value and the input to `save`.

[audited_round_trip](tests/schema/archived.prvb) closes that gap
for callers willing to compare the original with the borrowed result.
It calls the ordinary writer, checks the framing, validates all fields and
compares them before allocating a copy. The compiler proves that **every
successful return preserves all five fields**. [The comparison
loop](src/compare.prvb) proves equality of each prefix, then uses
list extensionality to obtain equality of the entire model. It now reuses
the public list lemma in `foundation/mem`.

This guarantee allows rejection. It doesn't prove that every encodable
input is accepted, or that a standalone `save` produces a particular byte
sequence. Normal borrowed access and the fixed record proof incur no
extra read-back comparison. On allocation failure the owned path aborts.

### Check the generator too

Run `python3 examples/rkyv/check_derive.py --mutations --proverb "$p"`
with `p` set as in the [instructions](README.md#checks). The script checks
the input grammar, compares regenerated source byte for byte, then
changes one line at a time in a temporary package.

| Mutation | Observed result |
|---|---|
| Increment the serial number while archiving a ticket | P0312 on the fixed record's interpretation |
| Increment the ID in the owned user decoder | P0312 on the decoded ID |
| Skip the ID comparison during read-back | P0312 on the claimed equality |
| Write zero as the ID in standalone save | Still checks. The audit rejects the mismatch and the client expecting success fails |
| Write zero as the ID in the fused round trip | P0312 in checked_round_trip |

I also generated a second temporary module with a nested ticket and
point, two optional scalars and a separate record containing two vectors
and a text field. An optional-only record round-tripped without a heap
permission. Generated source is ordinary Proverb. The generator chooses
the schema, so changing the input type, field order or representation
requires compatibility tests even when all the proofs check.

### Two more compiler cases

For slices, the direct comparison below reports P0300 on `a == b`.
A reusable library comparison with a content contract would remove most
of [compare.prvb](src/compare.prvb).

```proverb
fn same(a: &[u8], b: &[u8]) -> (ok: bool) gives(@(ok ==> a === b)) {
    a == b
}
fn main() {}
```

This second case reports P0300 on a bound on the model of a type
parameter. The package uses a small `Compare` trait whose method gives
the implication directly. All nine scalar implementations are checked.

```proverb
use std::logical::{ModelOf, ExactEquiv};

fn same<T: Eq + Copy>(a: &T, b: &T) -> bool
    where ModelOf<T>: ExactEquiv
{
    a.eq(&b)
}
fn main() {}
```

### Measurements after adding the codecs

At `667d97f8` all 17 tests passed in development and release. I also
copied the nine new test bodies into temporary executables, passing the
root permissions by borrow, and ran them through the release C backend.
All nine passed. The same release driver, environment, [frame
workload](README.md#work-per-call) and five-sample procedure as the
initial run gave the following results.

| Operation | Median | Range |
|---|---:|---:|
| Fresh check | 2,660 ms | 2,435–3,373 ms |
| Development build | 2,488 ms | 2,433–3,116 ms |
| Unchanged development rebuild | 2,707 ms | 2,372–2,940 ms |
| Release build | 2,959 ms | 2,680–3,505 ms |
| Release time per call | 1.158 µs | 0.893–1.979 µs |

The initial and extended builds had identical 2,356-byte LLVM release
`.text` sections for the benchmark object, compared with `objcopy` and
`cmp`. All batches returned 35,602,398,060,544. The compile measurements
include the new library modules. The generated types live in the test
client, outside the timed binary build. These runs do not measure the
cost of deriving a schema, comparing fields or allocating owned results.

### Moving a nested table

The relative-address test copies the complete buffer, overwrites a source
byte and checks the destination through a typed pointer and two levels of
slices. The leaf starts at 70,000 bytes. Moving it beyond the old 16-bit
limit works in both development and LLVM release builds. Reversed or short
ranges, a past-end pointer, an unaligned word and the byte 2 as a boolean
fail validation. An aligned empty range at the end is valid.

The first resolver used `usize::checked_add`. It checked but failed to
build with P0300 because the body is pending. Testing the remaining space
before addition handles the 32-bit overflow case without that call.

### Dedicated roots

The old client used a valid RV frame with the wrong field kind to test
schema rejection. It failed when the generated writer stopped producing
an RV directory. The legacy test now writes that frame with Writer and
calls load_v1 on both versions of the input. The compact test changes
each byte of the schema tag and relative offsets separately, then checks
a bad boolean and an invalid text payload. The tests also move an intact
archive, try an unaligned base and require that a short destination or
small cap fails before changing its sentinel bytes.

The five generated-client tests passed in development and LLVM release.
The 64-friend User occupies 568 bytes, including its 40-byte root.

### Read back without comparing

The fused round trip writes a compact header and reads it through a
checked typed loan. The key fact needed in [transfer](src/transfer.prvb)
is that the loan reads the very bytes that were copied. A loan exposes
models, while the byte laws concern snapshots. The two new
[read-back lemmas](../../std/lifetime/body.prvb) use the witnesses of
`reads_model`, injectivity for octets and uniqueness of a typed read to
bridge that gap. Both have checked bodies. Applying the generic proof
directly to a slice hit P0907, so the slice lemma keeps its projection
explicit throughout.

The vector proof uses this law at the destination, then the existing
copy contract. Text validates the written UTF-8 and uses the byte slice
copy contract. A logical function recovers an optional scalar from its
presence bit and value. No field-by-field equality pass runs at runtime.
The independent audit is still available. The client checks both the
returned values and all 256 destination bytes against the ordinary writer.

The proof is about a successful fused reconstruction. It does not say that
a future independent reader will accept every saved buffer. Changing
the ID in the fused writer now fails during checking. The independent
writer mutation still reaches the client.

### More model shapes

[The second schema](tests/shapes/model.prvb) exercises three different
ownership patterns. The enum stores a checked tag and initialized fields
for all its alternatives. It uses the same exact snapshot theorem as
Ticket. Wrapping a generic slice loan in a new generic struct hit P0907
on the snapshot parameter. Returning the slice loan directly works and
allows callers to borrow it without allocating a wrapper.

The linked list writer traverses first and writes as it returns. Its proof
preserves the entire destination on failure, including depth exhaustion.
A 128-node list passed the round trip and produced identical bytes after
reconstruction. Adding a 129th node failed with the sentinels intact.
Reading and releasing a list are iterative. The list does not yet have an
inductive equality proof for its reconstructed nodes. In this checkout the
recursive snapshot size helpers used by the RFC 0108 example produced
P0203 when referenced from a generated sibling module.

### Proving the faster path

On the 16-byte name the state machine was doing general UTF-8 work
for each ASCII byte. The new prefix loop tests four independent bytes
together. Each step carries an equivalence between the remaining input
before and after that byte at state zero. A mixed group resumes the full
decoder at the beginning of that group. The suffix proof and final
acceptance condition are unchanged. The archive tests put a four-byte
code point at each of thirteen positions, then try truncation, a missing
continuation, an overlong form and an out-of-range value.

The generic column now has a fused read-back proof for every element
model, with the layout and stride requirements explicit in its contract.
The ordinary column test also stores archived enums and corrupts the tag
of the second element. Incrementing the active enum payload in the
generated serializer gives P0312 at the restore guarantee. A separate
User client releases its source and reads a 65,580-byte archive whose
text starts past byte 65,535.

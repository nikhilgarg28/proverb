# 51 · Borrowed archives

Can an application open an unfamiliar byte buffer, validate the directory
once and read typed records in place? This package uses the byte views from
[RFC 0111](../../design/rfcs/0111-repr-and-transmute.md) to do that without any trusted
declarations in the package. It relies on Proverb's compiler, standard
library and their existing trust boundaries.

The design borrows the idea of archived access from Rust's
[rkyv](https://rkyv.org/). It has its own small wire format. It cannot read
Rust rkyv files, derive an archived representation for an arbitrary object
graph or manage cycles. The caller owns the storage.

## Start with your own type

[The model](tests/schema/model.prvb) is an ordinary client module. The
following declaration uses [Text](src/records.prvb) because Proverb's
standard library doesn't yet provide an owned string implementation.

```proverb
use rkyv::records::Text;

#[derive(!Discard)]
pub struct User {
    pub id: u64,
    pub name: Text,
    pub friends: Vec<u64, Malloc>,
    pub group: Option<u32>,
    pub score: Box<u16, Malloc>,
}
```

[derive.py](derive.py) reads this file and writes an ordinary sibling
[archived.prvb](tests/schema/archived.prvb). Import both modules as in
[the client](tests/derived.prvb). Run the generator from the repository
root with a release driver built with RFC 0111.

```sh
p=compiler/target/release/proverb
python3 examples/rkyv/derive.py examples/rkyv/tests/schema/model.prvb --proverb "$p"
"$p" test --manifest-path examples/rkyv/Proverb.toml --test derived
```

The output is committed. A consumer only needs Python when changing a
model or checking regeneration. This is a source generation step outside
the compiler. The only derives the compiler sees are built-ins. All the
generated code, including its proofs, goes through the normal checker.

1. Call `user.save<128>(&mut out[..])` with a 128-byte limit on
   the complete encoded record. The result is `None` or the exact length to lend. The
   example uses backing storage aligned to eight bytes.
2. Inside `using bytes.lend() as raw`, call `ArchivedUser::load(raw)`.
   Success gives a checked view of each field. For example, `v.id.get()`
   reads one scalar and `&v.friends.deref()` borrows all the IDs in place.
   The source user can already have been released.
3. If the data must outlive the loan, call `v.deserialize()`. The new
   user owns its allocations. Call `release()` once per owned user.
   Owned reconstruction uses `Heap` and `Abort` for allocation failure.
   The writer and ordinary reader need neither.
4. For a checked round trip, use `user.checked_round_trip<128>(&mut out[..])`.
   It writes and reads back each region in turn. A successful result has
   the original ID, optional group, text bytes, friend IDs and boxed score.
   The [proof](src/transfer.prvb) connects a typed read to the bytes
   just copied. The equality evidence is erased. There is no second
   pass comparing the result to the input.
5. To exercise the ordinary writer and reader independently, use
   `user.audited_round_trip<128>(&mut out[..])`. This reopens the whole
   buffer and compares every field before reconstructing the user.
   Both methods give the same field guarantees on success. Either can
   reject **after** writing, for example if a typed read is misaligned.

### Supported models

- Fixed records use `#[derive(Copy)]` with `bool`, signed or unsigned
  8/16/32/64-bit integers and previously declared fixed records. The
  generator inserts initialized bytes at alignment gaps. The compiler
  checks that the final representation has no implicit padding.
- Variable records accept the same scalar types, `Text`, `Option<T>`,
  `Vec<T, Malloc>` and `Box<T, Malloc>` with scalar `T`. Use
  `#[derive(!Discard)]` for owning types and `#[derive(Copy)]` for
  option-only and scalar fields. A boxed scalar lives inline in the root.
  A vector borrows a contiguous tail.
- A `Copy` enum can have up to 256 variants, each with zero or one
  scalar payload. The generated record has a checked byte tag, space
  for each payload, and explicit zeros for unused fields and padding.
  The fixed record proof below also applies to enums.
- A generic record such as `Column<T: Copy>` can own a single
  `Vec<T, Malloc>`. The generated methods require `IntoBytes` and
  `TryFromBytes` on the element type. `Column<u32>::load(raw)` gives a
  borrowed `Ref` to the entire checked slice. The checked round trip
  proves equality of every element model, including for empty vectors.
  Columns can contain generated wire types such as `ArchivedStatus`.
  The caller chooses the element type. The schema number identifies the
  declaration and cannot
  distinguish all instantiations of the same generic type.
- A recursive record can hold a scalar and an
  `Option<Box<SelfType, Malloc>>` naming the enclosing type. The codec
  flattens the nonempty chain into traversal order. It limits both
  writing and reading to 128 nodes. Reconstruction and release use
  loops. The generator does not support arbitrary trees, cycles, shared
  object graphs, or general nested type expressions.

See [the declarations](tests/shapes/model.prvb) and
[their client](tests/shapes.prvb). Regenerate them with
`python3 examples/rkyv/derive.py examples/rkyv/tests/shapes/model.prvb --proverb "$p"`.
Use public declarations in a separate module. The parser accepts the
optional `Text` import shown above and rejects unsupported declarations.

The [sequence envelope](src/sequence.prvb) used by columns and chains
has a 32-bit schema and a 32-bit total size followed by the typed data.
It accepts nonzero element widths with alignment up to eight bytes.
The caller lends exactly the written prefix. These formats use native
byte order and have no heap pointers.

### Generated variable layout

[The layout generator](packed.py) builds a dedicated native-endian root
for each schema. Scalars, boxed scalars and the tag and value of each
optional field live inline. A 32-bit CRC of the version, record name and
ordered field descriptions catches accidental schema mismatches. It
cannot authenticate data. Each variable tail has two 32-bit byte offsets
relative to this record. Tails follow the fixed root in descending element
alignment order. A wider element has a stride divisible by every narrower
alignment, so this order needs no uninitialized gaps.

The writer checks the complete size, the requested cap and the destination
before writing anything. It copies the root and each variable tail straight
to the caller's buffer. The cap allocates no scratch array. The reader
requires a contiguous run from the end of the root to the end of the
supplied slice, with valid alignment, element representations and UTF-8.
An eight-byte-aligned buffer is sufficient for all supported scalars.
The complete value may occupy up to 4,294,967,295 bytes, subject to the
caller and target limits.

This changes the generated wire format. For data from the original
directory writer use `ArchivedUser::load_v1` explicitly. The separate
RV v1 frame and its public API remain available below.

## Fixed records

[The codec traits](src/codec.prvb) separate an application type from its
wire type. `Archive<W>::restore` gives a logical meaning to the wire value.
`Serialize` proves that producing it preserves the source snapshot.
`Deserialize` proves that the result has that meaning. The generic
[round trip](src/codec.prvb#L91) serializes to an actual byte array and
uses the checked reader. For matching representable layouts the proof
rules out rejection and establishes exact snapshot equality, including
nested fields. It needs no runtime comparison. See the
[Ticket client](tests/derived.prvb).

Call `access` to borrow a fixed record from arbitrary bytes and
`read` to copy it from a fixed-size byte array. Both can reject malformed
data. For alignment-one records [borrow_back](src/codec.prvb#L121)
proves that viewing the original as bytes and back preserves its snapshot.

## Read a record

```proverb
use rkyv::api::open;

fn first_byte(bytes: &[u8]) -> Option<u8> {
    using bytes.lend() as input {
        let archive = open(input)?;
        let first = archive.get(0)?;
        let part = &first.deref();
        if part.len() == 0 { None } else { Some(part[0]) }
    }
}
```

The loan covers the title, directory and body. A program can pass the
result of `get` straight to `open` for a [nested archive](tests/archive.prvb#L365).
Reading the header or a directory entry copies a small value. The directory,
title and record contents stay in the original buffer. No heap allocation
is needed. Writing with `pack` copies into a caller-supplied buffer. Pass
exactly the first `n` bytes of that buffer to `open` after `pack` returns
`Some(n)`. The enclosing slice sets the end of the archive.

## Relative addresses

[RelPtr<T> and RelSlice<T>](src/relative.prvb) use native-endian 32-bit
byte offsets from the start of a borrowed buffer. Resolving a pointer
checks the end of the object before projecting the range. Resolving a
slice also checks the order, stride and element representations. The
returned reference shares the loan of the buffer. To interpret offsets
relative to a nested archive, pass its own subrange as the base.

The [relocation test](tests/relative.prvb) moves a table with nested
references beyond byte 65,535. These types work independently of RV v1.

## Wire format

Header and directory words are little-endian. The header and entries have alignment
one, so the archive can start at an odd address.

| Bytes, half-open | Meaning |
|---|---|
| `0..4` | ASCII `RV`, version 1, reserved byte 0 |
| `4..6` | Absolute offset `directory_end` |
| `6..8` | Absolute offset `data_start` |
| `8..directory_end` | Whole six-byte entries |
| `directory_end..data_start` | UTF-8 title |
| `data_start..len` | Body of at most 65,535 bytes |

Each [entry](src/lib.prvb) contains two words `start` and `end` relative to
the body, a boolean byte (0 or 1) and a priority (0–7). The flag is
metadata. Disabled records remain readable. Ranges may overlap, coincide
or be empty. The header, directory and title together fit in 65,535 bytes,
so there can be at most 10,921 entries.

[Opening](src/impl.prvb#L40) checks the header, both cuts, the directory
representation, UTF-8 and every range. Invalid input returns `None`.
An archive with a valid directory can still have arbitrary bytes in a
payload. `objects<T>(i)` checks the selected slice's alignment, size and
validity for `T: TryFromBytes` each time. The [client](tests/archive.prvb#L228)
uses a two-byte `Band` with a checked `low <= high` invariant. Its width
function can then subtract without another guard. The application chooses
the schema and byte order for typed payloads.

### Typed directory

[Writer<S, B>](src/records.prvb) stages exactly `S` rows and up to `B`
body bytes before calling `pack`. It writes an empty title and zero-filled
gaps to align each payload to eight bytes relative to the archive start.
Typed payloads and links use native byte order. Cross-target portability
is limited to compatible layouts. The reader checks actual alignment,
including after relocation. Use a backing buffer like the
[aligned array in this test](tests/derived.prvb).

| Priority | Typed payload |
|---|---|
| 0 | One fixed value |
| 1 | UTF-8 text, retaining both the byte and text views |
| 2 | Contiguous elements with positive stride |
| 3 | Optional value. A clear flag requires zero payload bytes |
| 4 | One boxed value stored without its allocation address |
| 5 | Sorted unique 32-bit key/value pairs with borrowed binary search |
| 6 | `Choice<L, R>`. The flag selects the right variant when set |
| 7 | A shared link to an earlier directory index |

A `Link` is an archive-relative index. The indexed row supplies the
body-relative byte range. Two links can share a single payload.
[The target contract](src/records.prvb#L270) proves each successful
step decreases the index. Callers choose the schema. The tags distinguish
container kinds but cannot distinguish every pair of scalar types with
the same layout. There is no runtime type registry, automatic detection of
shared heap ownership, cycle reconstruction or in-place editing.

## What a caller can prove

- The [constructor](src/spec.prvb) succeeds exactly when the endpoints are
  ordered and priority fits. It preserves both endpoints, flag and priority.
  `pack` checks the ranges against the actual body. On failure the entire
  destination is unchanged. On success the returned byte count is exactly
  `8 + 6 * rows.len() + text.len() + data.len()` and fits the destination.
- A successful open carries an erased proof relating **every** entry to the
  body length. `get` checks an index at runtime. With an index proof,
  [payload](src/impl.prvb#L196) returns a borrowed slice directly. Its
  contract equates that slice to the indicated part of the body. Neither
  lookup needs to rescan the directory. The underlying projections can
  still perform bounds checks.
- [read_record](src/impl.prvb#L397) proves the length and origin of every
  byte. An [independent caller](tests/archive.prvb#L33) proves that two
  records with the same start agree throughout their common prefix, even
  when their lengths differ.

The certificate describes a directory and a length. It does not authenticate
the body. For the general RV frame the exact bytes written on success, the
complete acceptance criteria of `open` and the ordinary `save` followed
by `load` still rely on tests. A checked read-back can reject a mismatch.
The [diary](DIARY.md) shows which errors are caught at each step.

## Checks

Use a [release driver](../PROGRAMS.md#run-a-benchmark) with RFC 0111.
From the repository root run

```sh
p=compiler/target/release/proverb
"$p" test --manifest-path examples/rkyv/Proverb.toml -- --require-match
"$p" test --release --manifest-path examples/rkyv/Proverb.toml -- --require-match
python3 examples/rkyv/check_derive.py --proverb "$p" --mutations
python3 examples/check_scenarios.py --mutations --package rkyv --driver "$p"
python3 examples/bench.py rkyv --samples 5 --proverb "$p"
```

The [tests](tests/archive.prvb) compare the writer against hand-written
bytes, exercise truncation and word boundaries, and classify all 256 byte
values at each of 20 positions in one archive using a separate oracle.
[Typed record tests](tests/records.prvb) cover shared offsets, invalid
payloads and sorted-key checks. [Codec tests](tests/codec.prvb) use the
public proofs in a separate package. [Generated clients](tests/derived.prvb)
exercise heap cleanup, record reconstruction and bad input.

## Work per call

This is the original frame workload. It excludes code generation, owned
reconstruction and the optional comparison pass. [bench](src/main.prvb) builds 64 six-byte entries, a four-byte title and a
2,048-byte body. It writes 2,444 bytes, opens them and visits each of the
64 records four times. All setup is timed. The checksum can be computed
independently of the codec. Start at the seed. For each `j` from 0 to 255
choose `i = (seed + 37*j) % 64`. The two bytes read are `(seed + i) % 256`
and `(3*seed + i) % 256`. For each byte replace the sum with
`31*sum + byte` modulo 2³². [bench.json](bench.json) records the four
answers for seeds 42 through 39 and 16,384 calls per batch.

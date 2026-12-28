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

## Wire format

All two-byte words are little-endian. The header and entries have alignment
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
the body. The contracts leave the exact bytes written on success, the
complete acceptance criteria of `open` and an end-to-end round trip to
tests. The [diary](DIARY.md) shows a version bug the proofs let through.

## Checks

Use a [release driver](../PROGRAMS.md#run-a-benchmark) with RFC 0111.
From the repository root run

```sh
p=compiler/target/release/proverb
"$p" test --manifest-path examples/rkyv/Proverb.toml -- --require-match
"$p" test --release --manifest-path examples/rkyv/Proverb.toml -- --require-match
python3 examples/check_scenarios.py --mutations --package rkyv --driver "$p"
python3 examples/bench.py rkyv --samples 5 --proverb "$p"
```

The [tests](tests/archive.prvb) compare the writer against hand-written
bytes, exercise truncation and word boundaries, and classify all 256 byte
values at each of 20 positions in one archive using a separate oracle.
They also cover shared offsets, invalid typed records and nested archives.

## Work per call

[bench](src/main.prvb) builds 64 six-byte entries, a four-byte title and a
2,048-byte body. It writes 2,444 bytes, opens them and visits each of the
64 records four times. All setup is timed. The checksum can be computed
independently of the codec. Start at the seed. For each `j` from 0 to 255
choose `i = (seed + 37*j) % 64`. The two bytes read are `(seed + i) % 256`
and `(3*seed + i) % 256`. For each byte replace the sum with
`31*sum + byte` modulo 2³². [bench.json](bench.json) records the four
answers for seeds 42 through 39 and 16,384 calls per batch.

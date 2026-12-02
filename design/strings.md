# Strings

- **Status:** superseded

A study of text in Proverb, kept for its reasoning. The outcome is chapter
15 of the specification, which differs from the proposal below in three
ways: a `str` is always valid UTF-8, with boundary facts required for
slicing; `char` is a built-in type; and C strings are byte slices with a
precondition.

## What constrains the design

- **No value holds a reference.** A borrowed string is a parameter or
  result mode, as a slice is. It cannot be a struct field.
- **Containers take an allocator per call** and are linear; the everyday
  form wraps one over the system allocator.
- **C expects a terminating zero** and Proverb calls C directly.
- **Shape preconditions are proved, not checked.** Any rule that a string
  must satisfy is a proof someone writes.

## The main choice: bytes, or guaranteed text

| | Guaranteed UTF-8 (Rust) | Bytes, UTF-8 by convention (Go, Zig) |
|---|---|---|
| A string value | Always valid UTF-8 | Any bytes |
| Slicing `s[a..b]` | Both ends must be character boundaries; Rust checks at run time | Any range |
| Decoding characters | Cannot fail | Total: an invalid sequence decodes to U+FFFD |
| Bytes from a file or socket | Validated before they are a string | Already a string |
| File paths, which are arbitrary bytes on Unix | A separate type | A string |

In Proverb the left column's run-time check becomes a proof. Every slice
of a string would need a proof that its ends are character boundaries, and
every function building a string a proof that the result is valid. That is
a large recurring cost for a property most code never relies on.

**Proposal: strings are bytes.** Validity is a predicate in the library,
`utf8(s) -> Prop`, with a `validate` function that turns a run-time check
into the fact. A function that truly needs valid text asks for it in
`needs`. A literal comes with the fact, proved by evaluation.

## The types

| Type | What it is | Where it comes from |
|---|---|---|
| `str` | Text, unsized, used as `&str` and `&mut str`. Same representation as `[u8]` | The language, as `[T]` is |
| `StaticStr` | A `Copy` handle on immutable bytes that live as long as the program. May be stored anywhere | The standard library, over one trusted fact |
| `String` | Owned and growable over the system allocator; has `Drop` | The standard library, wrapping `StringIn<SYS>` |
| `StringIn<a>` | Owned and growable; takes its allocator per call; `!Discard` | The standard library, over `VecIn<a, u8>` |
| `CStr`, `CString` | Borrowed and owned text ending in a zero byte with none inside, as proof fields | The standard library |

**Why `str` and not `[u8]` alone.** They hold the same thing. The
difference is what traits they implement: a `str` displays as text and
a `[u8]` as a list of numbers, and a signature that says `&str` says what
its bytes are for. Converting between them is free and total in both
directions: `s.bytes()` and `str::from(bytes)`.

**`StaticStr`.** A struct cannot hold `&str`, so an error message or a
table of names needs a value. Static data is never written and never
freed, so the right to read it can be duplicated: it is a proof, not a
permission.

```
#[derive(Copy)]
struct StaticStr { ptr: Ptr<u8>, len: usize, lives: @Static(ptr.addr, len) }
impl StaticStr { fn get(&self) -> &str }           // no permission needed
```

`Static` is created only by the compiler, for literals and for `const`
arrays. That it holds is the one trusted fact strings add.

## Literals

```
let greeting = "hello";                 // names the constant place, for this block
print_name("bob");                      // a literal where &str is expected needs no &
let e: StaticStr = "out of range";      // a value, because the type asks for one
let path = c"/etc/hosts";               // ends in a zero byte; for C
let pattern = r"\d+\.\d+";               // no escapes
```

- A string literal is a constant place of type `str`. Its model is known,
  so `utf8("hello")` and its length follow by evaluation.
- Where a `StaticStr` is expected, the literal is that handle. This is the
  rule integer literals already follow: the expected type picks the form.
- Escapes are `\n`, `\t`, `\\`, `\"`, `\0`, `\xNN` and `\u{..}`.
- `'a'` is an integer literal, the code point, typed by what is expected.
  There is no character type in the language; the library may define one.

## Operations

| Operation | Form | Proof needed |
|---|---|---|
| Length in bytes | `s.len()` | None |
| A byte | `s[i]` | `i < s.len()` |
| A sub-string | `s[a..b]` | `a <= b && b <= s.len()` |
| Decode one character | `s.decode_at(i) -> (code: u32, width: usize)` | `i < s.len()` |
| Compare, order, hash | `==`, `cmp`, `hash` | None; by bytes |
| Append | `string.push_str(s)` | None |
| Build from text | `String::from(f"..")`, `StringIn::from(alloc, f"..")` | None |
| To a C string | `CString::from(s)`, which copies and adds the zero | `s` has no zero byte, or the result is an error |

There is no `+` on strings: it allocates, and allocation is always a
visible call. There is no character iterator yet, because `for` covers
integer ranges only; a loop steps by `decode_at`'s width.

The model of a `str` is the sequence of its bytes. Text-level reasoning
uses a logic function from that sequence to code points.

## C

A C function that takes a string is imported with a pointer and a
precondition, as any C function is:

```
trusted "POSIX open(2)"
fn open(path: Ptr<u8>, flags: c_int) -> (fd: c_int)
    needs(&Range<u8>(path.addr, 0, n, f), @(ends_in_zero(n)));
```

`CStr` and `CString` carry that fact as a proof field, so a caller passes
`path.ptr()` and the hole finds the rest. `c".."` gives a `CStr` with no
copy.

## What this gives up

- **A `str` is not known to be valid text.** Rust programmers will expect
  it to be. Code that needs validity says so, and gets it from a literal,
  from `validate`, or from a function that promises it.
- **Lossy decoding can hide a bug** that Rust would surface as an error at
  the boundary.
- **`str` is one more built-in type.**

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| S1 | Strings are bytes; UTF-8 is a library predicate and not an invariant of the type | Yes |
| S2 | `str` is built in, with the representation of `[u8]` and free conversion both ways | Yes. The alternative is `[u8]` everywhere, as in Zig |
| S3 | A literal is a constant place of type `str`, written bare where `&str` is expected | Yes |
| S4 | `StaticStr`, a `Copy` handle over the trusted fact `Static` | Yes |
| S5 | `String` and `StringIn<a>`, mirroring the vector types | Yes |
| S6 | `'a'` is an integer literal; no character type in the language | Yes |
| S7 | `c".."` literals; `CStr` and `CString` in the library | Yes |

## Not done

- The functions of the string library beyond those listed.
- Whether `Static` also serves `const` arrays taken by address, and what
  the accessor origin rule says about a constant as a root.
- UTF-16 and Windows paths.
- Formatting of floats.

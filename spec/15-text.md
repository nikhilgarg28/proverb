# 15. Text

## Strings and characters

r[text.str]
`str` is text: a sequence of bytes that is valid UTF-8. It is unsized, as
`[T]` is, and is used as `&str` and `&mut str`. It has the representation
of `[u8]`. Its model is the sequence of its bytes, and `s.len()` is the
number of bytes.
A `#[repr(transparent)]` struct whose last field has type `str` can be
used where the text it holds may be (`layout.repr.transparent`).

r[text.str.valid]
Every `str` satisfies `utf8(s)`, where `utf8` is the logic function on a
sequence of bytes that says it is the UTF-8 encoding of a sequence of
Unicode scalar values. A function that produces a `str` proves it; a
function that receives one may rely on it.

r[text.char]
`char` is a Unicode scalar value: an integer from 0 to `0x10FFFF` that is
not a surrogate. It is `Copy` and four bytes. Its model is a `Nat`.
`c as u32` always succeeds. `char::from(n)` needs a proof that `n` is a
scalar value.

r[text.bytes]
`s.bytes()` yields a `str` as `&[u8]`, over the same memory.
`str::from(b)` yields a `&[u8]` as `&str` and needs `utf8(b)`.
`utf8_check(b)` tests a byte slice and gives that fact on success:

```
fn utf8_check(b: &[u8]) -> (r: Result<(), Utf8Error>)
    gives(@(r.is_ok() ==> utf8(b)));

utf8_check(bytes)?;
let text = &str::from(bytes);
```

r[text.mut]
Through `&mut str` only operations that keep the text valid are offered.
There is no assignment to a byte of a `str`.

## Boundaries

r[text.boundary]
`boundary(s, i)` is the logic predicate that `i` is 0, or the length of
`s`, or the position of a byte that begins a character. `s.is_boundary(i)`
tests it and gives the fact:

```
fn is_boundary(&self, i: usize) -> (r: bool)
    gives(@(r <==> boundary(self, i)));
```

r[text.slice]
`s[a..b]` yields the `str` between two positions. It is a proved operation
([ops.split](06-operations.md)): it needs `a <= b`, `b <= s.len()`,
`boundary(s, a)` and `boundary(s, b)`, and emits no check. `s[a..]` and
`s[..b]` need the fact for the one position written. There is no `s[i]`;
a byte is `s.bytes()[i]`.

r[text.decode]
`decode_at` reads the character at a boundary and says where the next one
starts. It cannot fail.

```
fn decode_at(&self, i: usize) -> (c: char, width: usize)
    needs(@(i < self.len() && boundary(self, i)))
    gives(@(width === c.len_utf8() && i + width <= self.len() && boundary(self, i + width)
            && self[i..i + width] === encode_utf8(c)));
```

r[text.search]
A function that locates something in a `str` returns positions and the
facts that they are boundaries, so that slicing at them needs nothing more.

```
fn find(&self, c: char) -> (r: Option<usize>)
    gives(@(match r {
        Some(i) => occurs(self, i, c) && forall j: Nat. j < i ==> !occurs(self, j, c),
        None    => forall j: Nat. !occurs(self, j, c),
    }));

logic fn encode_utf8(c: char) -> Seq<u8>;              // one to four bytes; its length is c.len_utf8()
logic fn occurs(s: str, i: Nat, c: char) -> Prop {
    i + c.len_utf8() <= s.len() && s[i..i + c.len_utf8()] === encode_utf8(c)
}
logic fn occurs_bounds(s: str, i: Nat, c: char) -> @(occurs(s, i, c) ==> boundary(s, i) && boundary(s, i + c.len_utf8()));

let eq = line.find('=')?;
let key = &line[..eq];
let val = &line[eq + 1..];
```

A position that did not come from such a function is made usable by a
test: `assert(s.is_boundary(n));`.

r[text.compare]
Equality, ordering and hashing of `str` are those of its bytes. There is no
normalization.

## Literals

r[text.lit.str]
`"hello"` is a constant place of type `str`. A literal that is not valid
UTF-8 is an error. Its model is known, so facts about it follow by
evaluation. The escapes are `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\0`,
`\xNN` for a value up to `7F`, and `\u{..}`. `r"..."` is a literal with no
escapes.

r[text.lit.bare]
A string literal may be written where a `&str` argument is expected, with
no `&`. A byte-string literal may be written where `&[u8]` is expected.

r[text.lit.char]
`'a'` is a `char`. `b'a'` is a `u8`.

r[text.lit.byte]
`b"..."` is a constant of type `[u8; N]`. It may hold any bytes; `\xNN`
takes any value.

r[text.lit.c]
`c"..."` is a constant of type `[u8; N]` whose last byte is zero and which
has no other zero byte. It comes with the fact `c_string(bytes)` that says
so.

r[text.static]
`Static(a, v)` is the proposition that the bytes `v` are at address `a`,
are never written, and are never freed. It is a proof, so it may be
duplicated. It is created only by the compiler, for string and byte
literals and for constants. With it, the bytes may be read without a
permission:

```
fn static_bytes(p: Ptr<u8>, n: usize) -> (b: &[u8])
    needs(@(Static(p.addr, v)), @(n === v.len()))
    gives(@(b === v));
```

r[text.lit.trait]
A string literal may also stand where a value of a type that implements
`Literal` is expected. The compiler calls `from_static` with the literal's
address, its length, and the facts.

```
trait Literal {
    fn from_static(p: Ptr<u8>, n: usize) -> Self
        needs(@(Static(p.addr, v)), @(n === v.len()), @(utf8(v)));
}

#[derive(Copy)]
struct StaticStr { ptr: Ptr<u8>, len: usize, .. }     // in the standard library
let message: StaticStr = "out of range";
```

`StaticStr` is how a struct or a collection holds text that is known when
the program is compiled. It is a library type; the language knows the
trait.

## Owned text and C

*(informative)* `String` owns growable text over the system allocator and
has `Drop`; it wraps `StringIn<SYS>`. `StringIn<a>` takes its allocator per
call and is `!Discard`. Both keep `utf8` as a proof field. There is no `+`
on text: joining allocates, and allocation is a visible call. Borrowed text
that must be stored is `Ref<k, str>` ([chapter 10](10-lifetimes.md)).

*(informative)* A C function that takes a string is imported with a pointer
and the precondition `c_string`. `CString` is an owned library type that
keeps that fact. Converting a `str` copies it and adds the zero, and fails
if the text contains a zero byte.

## Formatting

r[text.fmt.traits]
A value is turned into text by a trait whose method is given a closure
to call with each piece. There is one trait for each kind of text:
`Display` for people, `Debug` for programmers, and `Hex`, `UpperHex`,
`Binary` and `Exp` for numbers.

```
trait Display {
    fn fmt(&self, how: Spec, emit: |&str|);
}
```

The others have the same method. A sink is a closure and not a value
because no value can hold a reference to a file or a runtime; a closure
captures whatever places the caller has.

r[text.fmt.spec]
`Spec` is plain data: a minimum width, a fill character, an alignment, a
precision, and whether a sign and an alternate form are asked for. A type
ignores the parts that mean nothing for it.

r[text.fmt.literal]
`f"..."` is a formatting literal. It is a closure of type `|emit: |&str||`
that captures by `&` each place written in a hole, and whose body calls
`emit` with each piece of text and the matching `fmt` for each hole.

```
f"count: {n} of {total}\n"
// is
|emit| { emit("count: "); Display::fmt(&n, Spec::NONE, emit); emit(" of ");
         Display::fmt(&total, Spec::NONE, emit); emit("\n"); }
```

r[text.fmt.holes]
A hole holds a place expression, then optionally a colon and a format.

| Written | Means |
|---|---|
| `{x}` | `Display` |
| `{x:?}`, `{x:#?}` | `Debug`, and `Debug` with the alternate form, laid out over several lines |
| `{x:x}`, `{x:X}`, `{x:b}`, `{x:e}` | `Hex`, `UpperHex`, `Binary`, `Exp` |
| `{x:>8}`, `{x:<8}`, `{x:^8}` | Width with alignment |
| `{x:08}`, `{x:*>8}` | Width with a fill |
| `{x:.3}` | Precision |
| `{x:+}`, `{x:#x}` | A sign; the alternate form |
| `{{`, `}}` | A brace |

The compiler reads the format and produces the trait call and a `Spec`
constant. A malformed hole, and a hole whose place has a type that does not
implement the trait asked for, are errors. The grammar is fixed.

r[text.fmt.debug-derive]
`Debug` is derivable ([gen.derive](07-generics.md)). `Display` is written by
hand.

r[text.debug]
`debug!(f"...")` writes the text and a newline to standard error, returning ().
Its argument is a formatting literal with observational place captures under
text.fmt, not an arbitrary expression. Captures borrow; they transfer no owned
value or permission. Formatting obeys normal trait and permission requirements.
No facts, ownership discharge or control-flow guarantees escape this form.
The underlying diagnostic sink retains the trusted property that it changes
nothing a contract can see. A build setting removes debug! runtime formatting
and output entirely, but the literal, captures and formatting calls are still
name/type/proof checked. Elision cannot make a missing trait or permission legal,
prove a proposition, consume a linear resource or render following code
unreachable. Assertions and test-failure reporting use an always-enabled
diagnostic path, not removable debug! calls.

*(informative)* All ordinary printing is a method of what is printed to and
takes the runtime as an argument: `io.println(f"..")` for standard output,
`file.print(io, f"..")`, `conn.println(io, f"..")`. Each builds the closure
that buffers and writes, and returns the first error. `text.print(f"..")`
appends to a buffer the caller owns.

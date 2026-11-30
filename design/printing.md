# Printing and formatting

- **Status:** accepted

How a program turns values into text with no macros, no variadic functions
and no format strings interpreted at run time. The rules are in chapter 15 of the specification (`text.fmt`,
`text.debug`); there the sink takes `&str`.

## What other languages use

| Language | Mechanism | Available to Proverb |
|---|---|---|
| C | A variadic function and a format string read at run time | No. Unchecked, and there are no variadic functions |
| Rust | A macro that checks the format string and borrows the arguments | No macros |
| Zig | A format string examined by compile-time code | No compile-time code |
| Go | A variadic function over interface values, with run-time reflection | No interface values |
| C++ streams, Java builders | A chain of calls on a sink | Yes |

## The sink is a closure

In Go and Rust a sink is a value that implements a write interface, and
adapters wrap one sink in another by holding a reference to it. Proverb
has no values that hold references, so a formatter cannot keep "the file"
or "the runtime" inside itself. What Proverb does have is closures that
capture places and are passed down a call. So the sink is a closure that
takes bytes.

```
interface Display {                                // text meant for people
    fn fmt(&self, how: Spec, emit: |&[u8]|);
}
interface Debug {                                  // text meant for programmers
    fn fmt(&self, how: Spec, emit: |&[u8]|);
}
```

A function that prints builds the closure from whatever it has in scope.
Printing is a method of the thing printed to, and takes the runtime as an
argument, as a container's methods take an allocator:

```
// in the standard library
impl File {
    fn print<I: Fs>(&self, io: &mut I, text: |emit: |&[u8]||) -> Result<(), IoError> {
    let mut buf = [0u8; 512];
    let mut len = 0;
    let mut err = None;
        text(|bytes| { /* append to buf; when full, io.write_all(self, ..) and keep the first error in err */ });
        /* write what is left; return the first error */
    }
}
```

`io`, the file, the buffer and the error slot are local places the closure
captures. Nothing is stored anywhere. The same shape serves a network
connection, a fixed buffer on the stack, or a growing string with its
allocator.

- **`Spec`** is plain data: width, fill, alignment, precision, sign. It is
  a constant where it is written.
- **The kind of text is chosen by interface**, not by `Spec`: `Display`,
  `Debug`, `Hex`, `Binary`, `Exp`. Asking for hexadecimal of a type that
  has no `Hex` is a compile error.
- **`Debug` is derived** from a type's shape, which carries field and
  variant names ([derivation](derivation.md)). `Display` is written by hand.
- **For text built up over several statements** there is `Text<B>`, which
  owns a buffer `B` and offers `text.put(&n)` and the like, chained. It
  owns its buffer, so it holds no reference.

Written without sugar, a line of output is:

```
out.print(io, |emit| {
    emit("count: "); n.fmt(Spec::NONE, emit); emit(" of "); total.fmt(Spec::NONE, emit); emit("\n");
})?;
```

## Interpolation

A string literal with holes, bound to the library layer the way `?` is
bound to `Try` and `v[i]` to `Index`:

```
out.print(io, f"count: {n} of {total}\n")?;
out.println(io, f"{id:08x} {point:?} {name:>12}")?;
```

**Meaning.** `f".."` is exactly the closure above: it captures the places
in its holes by `&` and calls `emit` for each piece. Closures already
capture places and are already second-class, so the literal adds syntax and
no new kind of value. It is passed to a function and not stored.

**The grammar inside a hole follows Rust's**, which the intended users
know:

| Written | Means |
|---|---|
| `{x}` | `Display` |
| `{x:?}`, `{x:#?}` | `Debug`, and `Debug` laid out over several lines |
| `{x:x}`, `{x:X}`, `{x:b}`, `{x:e}` | `Hex`, upper-case hex, `Binary`, `Exp` |
| `{x:>8}`, `{x:<8}`, `{x:^8}`, `{x:08}` | Width, alignment, fill |
| `{x:.3}` | Precision |
| `{{`, `}}` | A brace |

The compiler reads it and produces the interface call and a `Spec`
constant. A malformed hole is a compile error. Libraries do not extend the
grammar.

**What goes in a hole** is a place expression: a name, a field path, an
index. Anything else is bound to a local first.

## The three ways to print

| Written | Goes to | Needs | For |
|---|---|---|---|
| `debug(f"..")` | Standard error, with a newline; a build setting removes every call | Nothing | Hunting bugs |
| `io.print(f"..")`, `io.println(f"..")` | Standard output | The runtime | Program output |
| `file.print(io, f"..")`, `conn.println(io, f"..")`, `text.print(f"..")` | A file, a connection, a buffer the caller owns | The thing, and the runtime if it does I/O | Everything else |

Every effect in Proverb goes through a value the function was given, so
printing needs a runtime in scope. That is right for a program's output: a
simulated runtime can capture and check it, a task's write does not stall
its scheduler, and a library that prints says so in its signatures. It is a
burden for a print added while hunting a bug, which would have to be
passed down through every caller.

`debug` is the one exception. It writes to standard error and takes
nothing. It returns nothing, a program cannot observe that it happened,
and it is a trusted function of the standard library: the one place a
function touches the outside world without saying so. It is not named
`print`, so that it is not used for a program's output.

## Compared with other languages

| | C `printf` | Go `fmt` | Python f-strings | Rust `format_args!` | Zig `print` | Proverb |
|---|---|---|---|---|---|---|
| Arguments checked against the text | By compiler warning only | At run time | At run time | At compile time | At compile time | At compile time |
| A format kind the type lacks | Undefined behaviour | A marker in the output | An exception | Compile error | Compile error | Compile error |
| Derived debugging output | No | By reflection | By `repr` | Derived | By reflection | Derived |
| Allocation to print | No | Yes | Yes | No | No | No |
| Text chosen at run time (translation) | Yes | Yes | No | No | No | No |
| Expressions in holes | n/a | n/a | Any | Names only | n/a | Places |
| Width taken from a variable | Yes | Yes | Yes | Yes | Yes | Not designed |
| A value that formats another by borrowing it | n/a | Yes | Yes | Yes | Yes | No |
| Printing with nothing in scope | Yes | Yes | Yes | Yes | Not since `Io` | `debug` only |

Where it is as strong as Rust: checking, derived `Debug`, no allocation,
static dispatch.

Where it is weaker:

- **No adapter values.** Rust code often returns a small struct that
  borrows some data and implements `Display` (a path, a byte string as hex,
  a joined list). Proverb cannot return a value that borrows. The
  equivalent is a function that takes `emit`, which cannot go in a hole.
- **A sink and usually an `io` are needed** for anything but `debug`.
- **No positional reuse** of one argument in two holes by index, and no
  run-time width yet.
- **Nothing can be proved about the output** unless a type opts in to the
  law below.

## Text that can be reasoned about

A serializer may need a proof that what it wrote is a particular sequence
of bytes, as a hash has its trace. That would be a second interface with a
logic function for the text of a model, and a `show` that is proved to
append exactly it. For a hand-written `show` the logic function repeats the
code, which is the duplication of [compile-time](compile-time.md). It is
not proposed for `Display` or `Debug`.

## What this depends on

- **Strings.** A literal needs a type. The working assumption is a `Copy`
  handle on immutable static bytes, with borrowed and owned strings
  designed separately.
- **Derivation by shape**, for `Debug`.
- **Closures that are passed on** to a further call, as `emit` is.

## Decisions

| Decision | Reason |
|---|---|
| `Display`, `Debug` and the radix interfaces take a closure sink and a `Spec` | A sink that is a value would have to hold a reference to a file or a runtime |
| Printing is a method of what is printed to, with the runtime as an argument; it buffers and returns the first error | The same convention as a container and its allocator |
| `f".."` literals are closure sugar, with Rust's grammar in holes | Printing is common enough to earn one piece of syntax, and the grammar is the one the intended users know |
| `debug` is an ambient channel to standard error that a build can remove | A debugging print should not change signatures |
| No law ties output to a logical text | It would repeat each `fmt` as a logic function |

## Not done

- Strings.
- How a derived `Debug` lays out nested values.
- Building a string from an `f".."` literal, and what that call looks like
  with an allocator.
- Number formatting of floats.
- Whether a closure parameter may be passed on to another call is assumed
  and not stated in the specification.

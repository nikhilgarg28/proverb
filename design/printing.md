# Printing and formatting

A study of how a program turns values into text with no macros, no
variadic functions and no format strings interpreted at run time. Nothing
here is in the specification.

## What other languages use

| Language | Mechanism | Available to Proverb |
|---|---|---|
| C | A variadic function and a format string read at run time | No. Unchecked, and there are no variadic functions |
| Rust | A macro that checks the format string and borrows the arguments | No macros |
| Zig | A format string examined by compile-time code | No compile-time code |
| Go | A variadic function over interface values, with run-time reflection | No interface values |
| C++ streams, Java builders | A chain of calls on a sink | Yes |

## The library layer

Three interfaces, with no language change.

```
interface Write {                                  // a sink for bytes
    fn write(&mut self, bytes: &[u8]) -> Result<(), WriteError>;
}

interface Show {                                   // text meant for people
    fn show<W: Write>(&self, out: &mut Text<W>, how: Spec);
}

interface Debug {                                  // text meant for programmers
    fn debug<W: Write>(&self, out: &mut Text<W>);
}
```

`Text<W>` wraps a sink and offers the calls that build output. It keeps the
first error it meets and ignores what follows, so a chain needs no error
handling until the end.

```
let mut out = Text::new(&mut file);
out.text("count: ").put(&n).text(" of ").put(&total).line();
out.text("id ").put_as(&id, Spec::HEX.width(8).fill('0')).line();
out.finish()?;                                     // the first error, if any
```

- **`put` takes its argument by `&`**, so nothing is moved, and returns the
  writer as a place, which is what lets calls chain.
- **`Spec`** is plain data: radix, width, fill, alignment, precision. It is
  a constant where it is written, and a type ignores the parts that do not
  apply to it.
- **`Debug` is derived** from a type's shape, which carries field and
  variant names ([derivation](derivation.md)). `Show` is written by hand.
- **Formatting into memory** uses a sink that appends to a string, and so
  takes an allocator like any container.

This layer is enough to print anything. It is wordier than a format string.

## Interpolation

A string literal with holes, bound to the library layer the way `?` is
bound to `Try` and `v[i]` to `Index`:

```
out.print(f"count: {n} of {total}\n");
out.print(f"id {id:08x}\n");
```

**Meaning.** `f"count: {n} of {total}"` is a closure literal. It captures
the places `n` and `total` by `&`, and its body is the chain above:

```
|t| { t.text("count: ").put(&n).text(" of ").put(&total); }
```

Closures already capture places and are already second-class, so the
literal adds syntax and no new kind of value. It can be passed to
`print`, and not stored.

**The part after the colon** is a small fixed grammar for a `Spec`, read by
the compiler and turned into a constant. A malformed one is a compile
error. It is not a format language that libraries extend.

**What goes in a hole** is a place expression: a name, a field path, an
index. Anything else is bound to a local first.

## A debugging channel

Every effect in Proverb goes through a value the function was given, so
printing needs a sink in scope. That is right for a program's output and a
burden for a print added while hunting a bug, which would have to be passed
down through every caller.

One exception is proposed: `trace(f"..")` writes to standard error and
takes no sink. It returns nothing, a program cannot observe that it
happened, and a build setting removes every call. It is a trusted function
of the standard library, and the one place a function touches the outside
world without saying so.

## Text that can be reasoned about

A serializer may need a proof that what it wrote is a particular sequence
of bytes, as a hash has its trace. That would be a second interface with a
logic function for the text of a model, and a `show` that is proved to
append exactly it. For a hand-written `show` the logic function repeats the
code, which is the duplication of [compile-time](compile-time.md). It is
not proposed for `Show` or `Debug`.

## What this depends on

- **Strings.** A literal needs a type. The working assumption is a `Copy`
  handle on immutable static bytes, with borrowed and owned strings
  designed separately.
- **Derivation by shape**, for `Debug`.
- **An accessor returning `&mut Self`**, for chaining. This exists.

## Decisions needed

| # | Decision | Recommendation |
|---|---|---|
| F1 | `Write`, `Show`, `Debug`, `Text` and `Spec` as the library layer | Yes |
| F2 | The writer keeps the first error; a chain is checked once at the end | Yes |
| F3 | `f".."` literals as closure sugar, with a fixed grammar for `Spec` | Yes. Printing is common enough to earn one piece of syntax |
| F4 | `trace`, an ambient channel to standard error that a build can remove | Yes |
| F5 | A law tying output to a logical text | Not for `Show` and `Debug` |

## Not done

- Strings.
- How a derived `Debug` lays out nested values.
- Whether `f".."` may be used to build a string directly, and what that
  call looks like with an allocator.
- Number formatting of floats.

# 11. Trust, C, and compilation

## What is trusted

r[trust.base]
The trusted base of a Proverb program is: the kernel that checks proof terms;
the compiler; the `Static` fact of literals and constants
([text.static](15-text.md)) and `debug` ([text.debug](15-text.md)); the token rules ([perm.rules](08-permissions.md)); `acquire` and
`release` of a `static mut` ([static.mut](03-values-and-places.md)); the
memory primitives ([mem.trusted](09-memory.md)); the lifetime rules
([life.rules](10-lifetimes.md)) if the program uses that library; and the
trusted C declarations the program imports.

r[trust.no-assume]
There is no `assume`, and no way to assert an unproved fact in Proverb code.
The only place a programmer states something unchecked is the declaration
of an imported C function.

## Importing C

r[trust.import]
`import "header.h" { .. }` declares C functions, types and constants for
use in Proverb. Only what the block declares exists. Each declaration is
complete in itself: an implementation needs the header only to check the
block.

r[trust.import.check]
An implementation checks an import block against its header with a C
compiler: that each function has the declared prototype, each struct the
declared size and field offsets, and each constant the declared value. A
package with an import block needs a C compiler to build; a package
without one does not.

r[trust.import.struct]
An imported struct is declared with all its fields, in order, and has C's
layout ([trust.layout](#layout-and-abi)); or it is declared with none, as
`struct sqlite3;`, and is then a type that exists only behind a pointer.

r[trust.import.const]
An imported constant is declared with its value: `const O_RDONLY: c_int = 0;`.

r[trust.import.name]
A declaration has the C name unless it gives another:
`fn read_some = read(fd: c_int, ..)`. A macro or an inline function is
declared as a function, and the implementation calls it through C code it
generates. A function with a variable argument list is declared once for
each list of arguments it is called with, each marked `variadic`.

r[trust.import.types]
`c_char`, `c_int`, `c_long` and the other C arithmetic types are names for
the integer types they have on the target. `Ptr<T>` is a pointer that is
not null, and `Option<Ptr<T>>` one that may be.

r[trust.import.out]
A parameter through which a C function returns a value is a pointer, with a
contract that needs the uninitialized cell and gives the initialized one on
the paths where the function writes it ([trust.conditional](#importing-c)).
There is no parameter mode for it.

r[trust.import.contract]
An imported function may be given a contract. The contract is assumed, not
checked, and the declaration must carry the keyword `trusted` with a string
giving the reason.

```
import "unistd.h" {
    trusted "POSIX read(2): stores at most n bytes at buf and returns the count, or -1"
    fn read(fd: c_int, buf: Ptr<u8>, n: usize) -> (r: isize)
        needs(spare: UninitRange<u8>(buf.addr, 0, n))
        gives(@(r <= n),
              got:  Range<u8>(buf.addr, 0, got_len(r), 1),
              rest: UninitRange<u8>(buf.addr, got_len(r), n));
}

logic fn got_len(r: Int) -> Nat { if r < 0 { 0 } else { r } }
```

r[trust.import.all-trusted]
Every imported function that Proverb code calls is declared `trusted`,
whether or not it has `needs` and `gives` blocks. The declaration asserts
its contract and also a frame: that the function reads, writes and frees
nothing for which Proverb code holds a permission, other than what its
`needs` block takes. A function with no pointer parameters can still break
that, by freeing or overwriting storage an earlier call handed out, so the
shape of the parameters is not evidence.

r[trust.import.state]
Where a C library keeps state that some of its functions invalidate, the
binding declares a permission for that state and puts it in the `needs`
block of every function that depends on it, by `&` for those that read it
and by `&mut` or by value for those that invalidate it.

```
import "cache.h" {
    trusted "returns a pointer into the cache, valid until reset_cache"
    fn lookup(key: u32) -> (p: Option<Ptr<Entry>>)
        needs(&CacheLive(g))
        gives(..);

    trusted "frees every entry"
    fn reset_cache()
        needs(old: CacheLive(g))
        gives(CacheLive(next(g)));
}
```

r[trust.import.several]
One C function may be given more than one trusted declaration, under
different Proverb names, when different callers hold different permissions.

r[trust.conditional]
A resource that a function returns only in some cases is expressed in one
of two ways: as the payload of an enum in the result, or as a permission
whose indices are computed from the result, as `got_len(r)` above. A `gives`
block never contains a `match` over permissions.

## Layout and ABI

r[trust.layout]
A struct's runtime fields are laid out as C lays out a struct with those
fields in that order. A union is laid out as a C union of its payloads. An
enum's layout is implementation-defined, except that `Option<Ptr<T>>` is a
nullable pointer.

r[trust.abi]
A function declared `extern fn name(..) -> R { .. }` has the C ABI and
exactly the C prototype its signature gives. Its signature uses only
C-compatible types. Its `needs` and `gives` blocks are erased, so a foreign
caller is bound by them only by convention.

r[trust.abi.pointer]
The name of an `extern fn`, or of an imported C function, where an
`extern fn(..) -> R` type is expected gives its address
([fn.pointer.extern](04-functions.md)). An ordinary function is passed to C
through an `extern fn` that calls it.

r[trust.abi.callback]
An `extern fn` called from C is given no permissions. To use a pointer it
receives, its body obtains the permission in trusted code.

r[trust.abi.call]
A value of an `extern fn` type is called only inside a trusted function.

r[trust.abi.export]
A `pub extern fn` is exported from its package under its own name,
unchanged, or under the name its declaration gives. An implementation
produces a C header for a package's exported functions and the C-layout
types they mention.

r[trust.abi.foreign]
Other languages use Proverb code through its exported C functions and
C-layout types. Generic functions, interfaces and contracts do not cross
the boundary.

## Compilation

r[compile.c]
The reference implementation emits C. Nothing in this specification depends
on that: an implementation may generate machine code directly.

r[compile.modules]
Modules, packages and what one depends on in another are defined in
[chapter 16](16-modules.md).

r[compile.proofs]
Proof checking is separate from code generation. A found proof may be
stored and rechecked without search.

r[compile.overflow]
Integer overflow is checked in every build mode.

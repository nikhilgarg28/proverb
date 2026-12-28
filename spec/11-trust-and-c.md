# 11. Trust, C, and compilation

## What is trusted

r[trust.base]
The trusted base of a Proverb program is: the kernel that checks proof terms;
the compiler; the `Static` fact of literals and constants
([text.static](15-text.md)) and `debug` ([text.debug](15-text.md)); the share rules ([perm.rules](08-permissions.md)); `acquire` and
`release` of a `static mut` ([static.mut](03-values-and-places.md)); the
memory primitives ([mem.trusted](09-memory.md)); the lifetime rules
([life.rules](10-lifetimes.md)) if the program uses that library; and the
trusted C declarations the program imports. Under RFC 0011 it also includes
the propositions explicitly assumed by admitted trusted bodies.

The trusted operations of [RFC 0111](../design/rfcs/0111-repr-and-transmute.md)
are `transmute`, `view`, `view_mut`, `try_view`, `align_to` and `zeroed`,
the bytes of the scalars and of `str` (`bytes.value`), and the fact that zeros
are the value `zero()` (`transmute.zeroed`). They also include the laws of
`coerce.match`, with `coerce`, `coerce_ref`, `coerce_mut`, `coerce_cells` and
`same_type`, the method `common` of a union, `Tagged`, `Ptr::address` and
`recast`. The other functions of that RFC are ordinary code over these.

r[trust.no-assume]
Ordinary Proverb bodies cannot introduce an unchecked proposition. RFC 0011
proposes the following exception inside an explicitly trusted function.

r[trust.assume.local]
In a function with a written body and an explicit `trusted "reason"` marker,
`assume!(P)` is an expression of type `@(P)` when `P : Prop`.
`assume!(_)` uses the expected proof type at the expression and is an error
if it does not determine the proposition. The innermost enclosing function
declaration must itself have the marker. The use must be in its body.
Headers and contracts are outside it. A closure or nested function has its
own body and cannot inherit the marker. Macro expansion checks authority
at the expanded use site. The resulting ordinary
proof captures the values in scope at this point and erases. The marker
alone introduces no proof of a guarantee and changes no ownership,
charter, initialization, totality or call-checking rule.

r[trust.assume.report]
Core admission checks each assumption against its enclosing trusted body,
the proposition at that program point and the proof that uses it. Every
admitted site contributes its declaration and package identity, written
reason, proposition and source location to the compiler's trust report,
including sites in unused checked bodies. Recover ownership and the reason
from the admitted unit and declaration, and the proposition from its checked
site. A build must reject inconsistent or missing provenance when reading a
cached certificate. Keep the record through caching,
specialization and erasure. A consumer can apply its dependency policy to
the reported origin. Calling a trusted function exposes its checked public
contract and confers no authority to introduce assumptions in the caller.

## Importing C

r[trust.import]
`use "header.h" { .. }` declares C functions, types and constants for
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
`c_char`, `c_schar`, `c_uchar`, `c_short`, `c_ushort`, `c_int`, `c_uint`,
`c_long`, `c_ulong`, `c_longlong` and `c_ulonglong` are declared in
`std::ffi` as aliases of the integer types they have on the selected target;
they add no type. The target's triple decides the two that vary: `c_char` is
`u8` where the target's C ABI makes plain `char` unsigned (aarch64, arm,
PowerPC, RISC-V and s390x, except on Apple and Windows targets) and `i8`
elsewhere, and `c_long` and `c_ulong` are 32 bits on Windows and on 32-bit
targets and 64 bits elsewhere. The header check also checks that the target's
C compiler agrees with the target on both. `c_void` there is a type with no values, written behind a pointer.
`Ptr<T>` is a pointer that is not null, and `Option<Ptr<T>>` one that may be.
The header check compares a prototype with C's own type compatibility, and
spells a type written with one of these names as C does: `c_long` is
`long`, so it matches a header that says `long`, while `i64` is `int64_t`.
In an import block, `const` before a pointer type marks a pointer to a
`const` value: `const Ptr<c_char>` is C's `const char *`. Each pointer is
marked on its own: `const Ptr<Ptr<c_char>>` is `char *const *` and
`Ptr<const Ptr<c_char>>` is `const char **`. The mark is part of the
declaration's C spelling, which the header check compares; it adds no
type, and Proverb code sees a plain `Ptr<T>`. It is an error outside an
import block and before any type but `Ptr`.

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
use std::ffi::{c_int, c_void};
use "unistd.h" {
    trusted "POSIX read(2): stores at most n bytes at buf and returns the count, or -1"
    fn read(fd: c_int, buf: Ptr<c_void>, n: usize) -> (r: isize)
        needs(spare: UninitRange<u8>(buf.addr, 0, n))
        gives(@(r <= n),
              got:  Range<u8>(buf.addr, 0, got_len(r), 1),
              rest: UninitRange<u8>(buf.addr, got_len(r), n));
}

logic fn got_len(r: Int) -> Nat { if decide!(r < 0) { 0 } else { r } }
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
use "cache.h" {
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
A charter that a function returns only in some cases is expressed in one
of two ways: as the payload of an enum in the result, or as a permission
whose indices are computed from the result, as `got_len(r)` above. A `gives`
block never contains a `match` over permissions.

## Layout and ABI

r[trust.layout]
An admitted `extern` type has the target C representation. An admitted
extern struct has C's layout for its fields in declaration order,
including padding and alignment. Ordinary user-defined types have
implementation-defined layout and no promised C ABI except as their
`repr` says (`layout.repr`). A `repr` promises a layout. It does not
promise that a value may cross to C. Imported types retain
the explicit representations checked against their headers; primitive
representations explicitly specified by the language are unchanged.
`Option<Ptr<T>>` is represented as a nullable C pointer.

r[trust.abi]
A function declared `extern fn name(..) -> R { .. }` has the C ABI and
exactly the C prototype its signature gives. Every input and result type qualifies as an extern type under the
rules below (unit is allowed only as a void result). Every defined `extern fn`, whatever its visibility,
must satisfy the conservative entry rules below. Imported C declarations
remain governed by `trust.import.all-trusted`.

r[trust.abi.definition]
A defined `extern fn` has no generic parameters and no nonempty `needs`
block. Its parameters are by value and contain no logical type, even
nested in a private field. The body is checked without caller-supplied
proofs or permissions; it may establish logical facts and charters itself
and call ordinary functions with contracts. Only pure propositions may
occur in its `gives` block; permissions and other logical results may not
cross this boundary. Neither contract block may contain an elision (`..`).

r[trust.abi.values]
The conservative value types for defined extern signatures are C-compatible
runtime integers, `bool`, floats, and explicitly `extern` nonempty runtime
structs that are `Copy` and `Discard` and whose fields recursively have
conservative extern value types. The result may also be unit, represented by C `void`. Empty structs,
unit parameters or fields, enums, unions, arrays, pointers, function
pointers, borrows, and types with logical parameters are not admitted by
this first rule. An implementation of a smaller core fragment may support
only the corresponding subset of these types.

r[trust.abi.type]
`extern` may annotate any type declaration, including a struct, enum,
union or type alias. It requests a supported C representation and is
checked even for a private or unused declaration. It is an error when
that representation is unsupported or the type does not satisfy
`trust.abi.values`; the annotation never silently erases logical
components to make a type eligible. The admitted arithmetic scalars
qualify intrinsically. A transparent alias inherits its target's
qualification; declaring it `extern` validates that target and cannot
qualify an ordinary target. Every nested user-defined field type must
itself be explicitly qualified, directly or through such an alias.

r[trust.abi.type.export]
An unrestricted `pub extern` type declaration publishes its C declaration
in the package header, even when no exported function mentions it.
`extern`, `pub(mod) extern` and `pub(pkg) extern` type declarations opt
into the representation without standalone publication. Complete layouts
of private extern dependencies required by a published value type or
function still appear in the header. An alias publishes a C typedef.
Types themselves have no binary symbol. `pub` without `extern` controls
only Proverb visibility.

r[trust.abi.checks]
Extern eligibility is checked from the declaration and the complete types
it mentions, including private fields; even a trivially provable `needs`
entry is rejected. No runtime check is inserted to make a signature
eligible. A programmer may write a function with an eligible signature
whose body explicitly checks a condition before calling an internal
function that requires it.

r[trust.abi.pointer]
The name of an `extern fn`, or of an imported C function, where an
`extern fn(..) -> R` type is expected gives its address
([fn.pointer.extern](04-functions.md)). An ordinary function is passed to C
through an `extern fn` that calls it.

r[trust.abi.callback]
An `extern fn` whose address is passed to C satisfies the same conservative
entry rules as a named export, including when it is file-, module-, or
package-visible. An ordinary function's address cannot be used as a C
callback. Calling a callback requires no permission or proof from C.

r[trust.abi.call]
A value of an `extern fn` type is called only inside a trusted function.

r[trust.abi.export]
Only an unrestricted `pub extern fn` is exported by name from its package,
under its own name or the name its declaration gives. `extern fn`,
`pub(mod) extern fn`, and `pub(pkg) extern fn` use the C ABI but have no
public foreign symbol; their names have the ordinary Proverb visibility.
Their addresses may be passed as callbacks. An ordinary `pub fn` is a
Proverb interface, not a foreign entry point. Implementations keep
non-exported definitions private in the final foreign artifact, using the
backend's linkage mechanisms.

An implementation produces a C header for the named exports and the
complete layouts of the extern value types in their signatures and of
standalone published extern types. A by-value type in a C header exposes all its runtime
fields to C, irrespective of their Proverb visibility.

r[trust.abi.foreign]
Other languages use Proverb code through its exported C functions and
C-layout types. Generic functions, traits and contracts do not cross
the boundary.

Ordinary functions have an implementation-defined calling convention.
Only extern functions promise the C calling convention; a backend may
use C internally without making its internal representation an ABI promise.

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

# What C and Zig have that Proverb does not

- **Status:** study

An audit against the specification, excluding threads. "Not specified"
means no rule mentions it. Any C function can be imported with a `trusted`
contract, so nothing here is unreachable; the question is what is missing
natively.

## Against C

| C has | Proverb | Matters for |
|---|---|---|
| Constants and constant tables | Constants are specified; computed tables are open | Lookup tables, codes, flags |
| Global mutable state, `errno` | Now `static` and `static mut` with a permission (`static.mut`); C's own globals go through imported accessor functions | C interfaces, embedded code |
| Function pointers | Now `fn(..) -> R` and `extern fn(..) -> R` (`fn.pointer`); closures can be stored as `move` closures | Callbacks into C, dispatch tables |
| Reinterpreting bytes | Only uninitialized memory can be retyped | Parsing, serialization, hashing, float bits |
| Wrapping unsigned arithmetic | Named functions on snapshots only; no runtime operations specified | Hashes, checksums, cryptography |
| Strings | Not designed | Everything |
| Out-parameters | Not designed | Most C interfaces |
| Variadic calls | Not specified | `printf`, `open`, `ioctl` |
| Conditional compilation | A body per target is proposed | Portability |
| Freestanding builds, linker control | Assumes a C library | Kernels, firmware |
| Fixed addresses, `volatile` | No pointer-integer conversion | Device registers |
| Field addresses, `offsetof`, container-of | No rule | Intrusive lists and trees |
| Bit-fields, packed and over-aligned structs | Not specified | Hardware and wire formats |

Absent on purpose: `goto`, `setjmp` and `longjmp`, the preprocessor,
implicit conversions, variable-length arrays.

## Against Zig, beyond C

| Zig has | Proverb | Matters for |
|---|---|---|
| `comptime` | Not adopted ([compile-time](compile-time.md)) | Generics, tables, printing, serialization |
| `defer`, `errdefer` | Neither; `?` is refused while a linear value is live | Fallible code over linear containers |
| Printing a value | No mechanism | Everything |
| `for` over a slice | Integer ranges only | Daily use |
| Wrapping and saturating operators, any-width integers, bit casts | Wrapping, checked and saturating methods, bit methods and float bits are specified (`ops.int.variants`, `ops.float.bits`); other widths are not | Low-level code |
| Packed structs, explicit enum tags | Enum layout is implementation-defined | Protocols, foreign interfaces |
| Sentinel-terminated slices | No strings | C strings |
| SIMD vectors | None | Performance |
| No dependence on a C library | Not designed | Embedded targets |
| Tests in the language | None | Tooling |
| Cross-compilation, build system, C translation | Imports C headers | Tooling |

## The design questions among these

| # | Question | State |
|---|---|---|
| 1 | Cleanup on early exit from code that holds linear values | Open; an ergonomic gap |
| 2 | What happens at compile time | Constants adopted; targets and derivation decided; constant functions open |
| 3 | Printing and formatting | Open; builds on derivation |
| 4 | Viewing plain data as bytes, and wrapping and bit-level operations | Open |
| 5 | Function pointers and global state | Open |

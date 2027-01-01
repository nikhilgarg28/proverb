# C11 backend

`emit` accepts the typed IR produced by `proverb-erase` and verifies it through
`proverb-codegen`. `emit_prepared` reuses a `Prepared` value so drivers can time
shared preparation independently of C generation. It emits one C11
translation unit with declarations before bodies and bodies generated
independently in parallel. Implementation identifiers carry source names
and use the backend's reserved namespace where needed. The output is
deterministic across thread counts.

`emit_modules` uses the same printer for a directory of C sources. Each
module has a source and header. The directory also contains runtime helpers
(`proverb.h`), shared layouts and declarations (`types.h`), and a header
for use by the generated sources (`modules.h`). Standard-library bodies
go in `std.c` and runtime bindings in `bindings.c`. Shared data storage goes
in `data.c` when needed. Compile and link all the generated `.c` files.
The module headers expose internal representation details to those files.
Use `--emit header` for a foreign caller's public header.

The internal representation is C structs in runtime field order, enums
with a `uint32_t` tag and payload union, and pointers for references and
borrowed arguments. Zero-sized components have no C member, local, argument or result payload.
Their type aliases use C void; no one-byte placeholder is emitted. Calls
with such results remain statements, and effects of arguments are already
explicit in the IR. Pointers to zero-sized cells carry an address only;
logical origin/slot identity is erased. Arrays use a struct containing an
array, slices a pointer and length, and function pointers typed C function
pointer aliases. C11's fixed-width types must exist on the target.

A borrow can be a view of storage declared at another C type, even
when it reaches a separately compiled function or a slice element.
The place expression supplies the address. Indirect loads copy the
bytes to a typed local with C11 `memcpy`. Stores evaluate their source into a typed local.
GCC and Clang store scalar words through a `may_alias` typedef so that
loops over borrowed arrays can vectorize. The attribute belongs on
the typedef. A cast alone can leave a stale load after a narrower store.
Other compilers, aggregates, pointers and wide integers use
`unsigned char`, which may access any object representation.
No aliasing flag is required of the consumer.

The distinction on stores matters for `tuple-of-places`. Ubuntu GCC
13.3 at `-O2` with fortified `memcpy` lost writes through a returned
pair of pointers. Its optimized code for the byte loop gives the
expected result.

`Options::model_memory` supplies explicit bindings for the five one-cell
memory primitives. Each binding checks its complete erased signature.
`External` bindings name functions the caller must supply; they are trusted
implementations of the core declaration's contract. The production backend
has no implementation of the fixtures' `mint` and `redeem` functions and no
fallback for unknown trusted calls. The integration tests supply those two
bindings in their C harness. Unused trusted declarations need no binding.

Arithmetic checks are present in every build mode at every supported width.
C11 helpers check bounds before signed arithmetic, operate on unsigned bits
for left shifts, and decode signed results without out-of-range signed casts.
Signed right shift is explicit sign extension; small unsigned operands avoid
C integer-promotion overflow. Division checks signed MIN / -1; core already
proves nonzero divisors and excludes that pair for remainder. Shift counts
are proved below the operand width. Helpers are emitted only for integer
types used by the program.

Library emission contains no host `main` or process-return policy.
`emit_executable_prepared` additionally requires a sealed entry selected from
checked original core and appends the host launcher. The ordinary Proverb
entry stays static. `header_prepared` reuses an `Trait` without repeating
verification. The test harness can still observe core return values directly,
independently of the executable process-status conversion.

Foreign entry classification is checked on the original core, before
logical arguments or fields disappear. Optional declaration `linkage` is
`Internal` (the default), `C` (private extern), or `{"Export":"name"}`
(named publication). Only defined externs with no logical requirements,
by-value u32/bool or admitted extern struct inputs/results, and optional
unit results pass. Structs must explicitly qualify, recursively, and be
nonempty, Copy and Discard. The core checks types used by function entries;
the backend checks standalone publication, alias targets, names and unused
extern representation requests. Marked enums are rejected even if unused.
The IR retains type-class flags and whether logical fields were removed,
so a surviving runtime layout alone cannot qualify a type. Both `emit` and
`header` validate these properties. Core aliases use
`type_exports: [["Name", resolved_type]]`; an erased logical alias target
has no runtime type and is rejected by the backend.

`header` (CLI `emit-header`) emits named prototypes and public extern types,
including standalone type declarations and the complete private layouts
they require. Namespaced private type names keep generated headers from
unrelated libraries independent. Type publication creates declarations,
not binary symbols. Extern fields retain their source names.

In single-file output, implementation functions have internal linkage.
In module output, cross-module references use namespaced symbols with
hidden visibility on compilers that support it. Exported wrappers live in
their module's source file and perform only ABI adaptation (notably internal unit to C void),
without validating inputs or synthesizing proofs. Private extern wrappers
also have internal linkage; future function-address lowering can select
those wrappers for callbacks. Function-address values select the checked internal implementation;
extern eligibility remains the conservative scalar/struct subset.
Compile generated implementation files separately from foreign source;
do not include or edit them to create extra unchecked entries. Ordinary
function and type representations are internal details, even though this
backend implements them using C.

`emit-c` and `emit-header` consume checked core JSON. The source elaborator
preserves extern qualification, publication and resolved extern aliases;
its successful `elab --core` output can feed these commands. Always check
that elaboration succeeded before using its output. Unsupported source
features and imported-header validation remain separate work.

For a supported source package and a separate C caller:

```sh
proverb elab --core path/to/package > core.json &&
proverb emit-c core.json > library.c &&
proverb emit-header core.json > library.h &&
cc -std=c11 -fstack-clash-protection -c library.c -o library.o &&
cc -std=c11 caller.c library.o -o app
```

Compile generated C with `COMPILER_FLAGS`, as `proverb build` does.
`-fstack-clash-protection` makes a large frame touch the stack in steps no
longer than the guard region (4 KiB on x86-64), so that a stack overflow always
faults there and never writes to the memory beyond it. Without the flag, a
compiler that does not turn it on by default lets a large frame step over the
guard page. Clang ignores the flag, with a warning, on a target for which it
has no such code.

Generated `i128` and `u128` use `__int128` when the C compiler advertises it
and supports the checked arithmetic builtins. Other targets use two `uint64_t`
words and C11 arithmetic.
Both paths preserve the checked overflow, signed division and finite shift
rules. To exercise the two-word path on a compiler with `__int128`, compile the
generated implementation with `-DPROVERB_FORCE_PORTABLE_INT128`:

```sh
cc -std=c11 -fstack-clash-protection -DPROVERB_FORCE_PORTABLE_INT128 -c library.c -o library.o
```

The preprocessor selection and helper definitions belong to the generated
implementation file. The public header is independent of the selection. The
layouts are private, including in the types of trusted external C bindings.

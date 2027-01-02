# Rust source output

`proverb build pkg --emit rust -o dir` prints a checked library. This
crate translates declarations and bodies. The driver selects the package,
keeps the checked snapshot, formats the result, checks it with Cargo
and publishes the workspace.

## First supported libraries

The fixtures in [the driver](../driver/tests/rust-output) cover the
`bytes` interface and LevelDB's hash and integer encodings. They use
machine integers, booleans, borrowed slices, plain Copy C records and
`Option`. The library needs only `core`. Tests use `std` under
`cfg(test)`. The public functions use the current spelling
`pub extern fn` until the explicit language change in RFC 0248.

A public C entry with a supported signature becomes a safe Rust function.
An ordinary public function stays inside the crate, with proof obligations
in its documentation. The C adapters below cover a subset of those signatures.
Package dependencies, generics, arbitrary callbacks and trusted bodies
are outside this step.
Unsupported selections or operations stop publication.

## Source and meaning

The printer joins each typed declaration with its physical source by
file and source span. Inline modules share a file. The written syntax
supplies the order, comments, parentheses and literal spellings.
Calls keep local imports and aliases when they name the resolved function.
Unsupported imports and Rust keywords get a diagnostic before formatting.
Trailing comments stay on their lines. The report records comments moved
out of expressions and documentation kept as ordinary comments when
a logical declaration disappears.
`proverb-source-print` supplies path components and contract documentation
for both source printers. A resolved primitive, callee or constructor
determines the operation. A user function called `truncate` is still a
function call. A proof-producing call with runtime effects cannot simply
disappear.

Local integer constants survive when their declared type and literal
agree with the folded value in the checked tree. Other initializers are
refused. A loop over an integer range prints as a Rust range. A custom
iterator needs its own checked mapping. The short-circuit operators
come from the two conditional forms used by type checking.

Run `cargo test -p proverb-driver --test rust_output` from `compiler`.
The tests generate independent Cargo workspaces and use a separate
safe client. They also check the visibility boundary and change a result
to verify that the client detects a wrong translation.


## The foreign entry

The `c-api` feature accepts integer and boolean arguments, borrowed
integer slices, and scalar, unit or integer record results. For an empty
slice the adapter creates an empty Rust loan without reading the pointer.
The driver uses
the verified export list and emits the C backend's header as `api.h`.
An unsupported signature blocks the feature for the whole library.
The reason is in `report.json`. The default Rust interface is unchanged.

A C caller can supply a non-default rounding mode or unmask an exception.
Rust [assumes default controls](https://doc.rust-lang.org/core/arch/x86_64/fn._mm_setcsr.html)
even in code without visible arithmetic. The generated `proverb_c_api.rs`
uses a [naked function](https://doc.rust-lang.org/reference/attributes/codegen.html#the-naked-attribute)
so that only assembly runs outside the defaults. The same entry works
when C calls it by address. The return crosses a non-unwinding ABI.

On Linux x86-64, save MXCSR and the x87 control word separately. Clear
pending x87 flags before loading a control word. On ARM64 macOS and
Linux, save FPCR. Each invocation uses its own stack frame. Both paths
keep all argument and result registers intact. SysV passes a seventh
and eighth integer on the stack. Forward just the slots the caller supplied.
An integer record over 16 bytes uses a hidden result pointer in the
first SysV integer slot. ARM64 passes that address in x8. The printer
refuses signatures beyond the supported eight slots. One flat record
argument with up to three scalar fields can accompany three other words.
A 24-byte record uses three SysV stack words even when registers remain.
ARM64 passes a pointer to a caller-provided copy. A final static
library can supply the panic implementation by depending on the printed
library with `c-api` enabled, as in `record_results_and_empty_slices`.

The driver's `controls_on_entry_and_callback` test instruments the printed
body to read the registers. A C host changes the controls twice, including
at a nested callback. Removing the restore instruction must fail the test.

## C functions supplied by the host

For an import of scalars, slices or borrowed opaque objects, the driver
checks the C header before printing. The report lists each header,
required symbol and trusted contract. The host supplies those symbols at
the final link. An ordinary wrapper borrows a handle for the duration of
the call. Only the raw pointer crosses the boundary, so Rust never needs
a layout for an opaque object. The handle and all functions requiring one
stay private to the crate. The C caller promises that the handle is live
and that its thread and borrowing rules hold.

The host must preserve the controls it received, including around any
nested call, and may never unwind into the generated code. The integration
test links a writer to a host, exercises null and non-empty buffers, and
checks that a safe client cannot re-export the function.

## Owned buffers

A builder with derived drop can have private scalar fields and vectors
of integers or plain scalar records using Malloc. For this subset the source never observes
capacity or allocator identity. Rust owns the buffers and the box
throughout. A C host can hold the opaque pointer, lend it, and return it
for destruction. The adapter reconstructs a box only on that last call.
A slice result borrows the builder and crosses as a pointer and length.

The storage helpers reserve fallibly before inserting. A failed push
returns its element. A failed box allocation returns the original value.
The caller of `or_abort` asks to end the process on error, so this path
requires `std`. The generated library never chooses a global allocator.
The typed record names its derived destructor. Only that method and
its implementation disappear. The printer checks both arms of the
allocation result before mapping destruction to Rust. A different
allocator or an explicit destructor is outside this subset.

A linear builder or cache has a different interface. The Rust type and
every function taking or returning it stay inside the crate, including
through a box. Its C caller must return the handle exactly once. Moving
the value out of the box releases the box. The checked body takes the
record apart, clears the vectors and gives each empty buffer back. A
private helper may take a vector by value with one element parameter.
The only supported concrete elements have no observable destructor.

An owned opaque C object inside a linear builder stays in the host.
Its private Rust handle contains the pointer and has no implicit cleanup.
The checked body borrows the pointer through the host adapter and finally
transfers it to the imported destructor. A borrowed result returns the
host pointer, never the address of the Rust handle. The `linear_handles`
test checks its identity and exactly one release from C. A separate
Rust client tries to import the handle and all three operations.

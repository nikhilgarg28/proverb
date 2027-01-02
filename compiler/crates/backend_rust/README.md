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
in its documentation. The C adapters below cover a subset of those signatures. Dependencies,
generics, allocation, callbacks and trusted bodies are outside this step.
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

Run `cargo test -p proverb-driver --test rust_output` from `compiler`.
The tests generate independent Cargo workspaces and use a separate
safe client. They also check the visibility boundary and change a result
to verify that the client detects a wrong translation.


## The foreign entry

A library with only register-sized integer and boolean arguments (at
most eight) and scalar or unit results can enable `c-api`. The driver uses
the verified export list and emits the C backend's header as `api.h`.
An unsupported signature blocks the feature for the whole library.
The reason is in `report.json`. The default Rust interface is unchanged.
The driver checks the workspace with the default features and again
with `c-api` when it offers that feature. A private nested module on
the path to a C entry becomes `pub(crate)` so the adapter can reach it.
The module stays private to Rust callers outside the crate.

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
A hidden result pointer needs its own ABI classification.

The driver's `controls_on_entry_and_callback` test instruments the printed
body to read the registers. A C host changes the controls twice, including
at a nested callback. Removing the restore instruction must fail the test.

The default Rust library still needs only `core`. Enabling `c-api`
links `std` for the final archive's panic handler and allocator.
The report records this separately as `c_archive_library`. For a
generated library named `controls`, run the following at the output root.

```sh
cargo rustc -p controls --locked --offline --release --features c-api --lib --crate-type staticlib
```

A helper name already used at the crate root gets a trailing underscore
until it is free. This applies to the test helper and the C adapter.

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
in its documentation. The C symbol adapters are a later step. Dependencies,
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

Local integer constants survive when their declared type and literal
agree with the folded value in the checked tree. Other initializers are
refused. A loop over an integer range prints as a Rust range. A custom
iterator needs its own checked mapping. The short-circuit operators
come from the two conditional forms used by type checking.

Run `cargo test -p proverb-driver --test rust_output` from `compiler`.
The tests generate independent Cargo workspaces and use a separate
safe client. They also check the visibility boundary and change a result
to verify that the client detects a wrong translation.

# Type and numeric decision examples

These are the accepted outcomes of RFC 0005, recording T1-T21 and
T12a/T12b. They are surface specification cases, not a claim of parser,
proof, ownership or backend support. No run results are recorded without
executing them. The build must report unsupported cases separately.

Target validation also checks the same source `fn f() -> usize {
4294967296 }`: accepted at 64 bits and rejected at 32. This is a target
matrix obligation, not an unconditional single-file litmus verdict.
Target artifacts must retain source type identity, reject incompatible
cached proofs, and emit concrete widths. Generic/accessor cases await the
corresponding model and pipeline support; unknown-method acceptance is not
successful validation of their contracts.

# Rust's spellings ([RFC 0004](../design/rfcs/0004-rust-spellings.md))

2026-12-02

- `interface` becomes `trait`; `import` becomes `use`, the C import
  included, with `import` and `export` reserved; a class is written in
  `#[derive(..)]`, and the compiler derives `Copy`, `Logical` and
  `!Discard`. The words are Rust's because the constructs are.
- Twenty-seven rule ids that carried the old words are renamed, among them
  `gen.interface` to `gen.trait`, `mod.import` to `mod.use` and
  `types.class.syntax` to `types.class.derive`. An RFC may rename ids
  until the first alpha.
- The specification, the standard library, the examples and the litmus
  programs are rewritten, and the parser reports each old spelling with
  the new one.
- An implementation of `Copy`, `Discard` or `Logical` is an error
  (P0223); a declaration has one derive list.

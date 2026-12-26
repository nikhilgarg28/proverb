# proverb-fmt

`format_source(source, SourceKind::Module)` returns formatted source or an
error. [proverb fmt](../driver/README.md#formatting) uses this grammar.
The formatter corpus also exercises the syntax of historical fixtures.

## Layout

The formatter walks the original syntax tree before configuration selection
or expansion. It changes whitespace and optional trailing commas. A supported
list gets a trailing comma when it breaks and loses one when flat. Keep
the comma in a singleton tuple, even on one line. Keep punctuation in
suppressed regions, assertion operands and line-sensitive fixtures. The limit is 100 display columns with four
spaces per indentation level. Comments, literals and unbreakable expressions
can exceed the limit.

A function or loop header stays on one line when the whole header fits,
including the opening brace. Attributes and the body have independent layouts.

```proverb
fn first(v: &Vec<u32>) -> u32 needs(@(v.len() > 0)) {
    v[0]
}
```

When the header breaks, each contract starts on an indented line and the
brace aligns with the declaration. Contract lists can break independently.
Keep the order of clauses, predicates and entries.

```proverb
fn first_element_of_nonempty_vector(v: &Vec<u32>) -> (r: u32)
    needs(valid: @(v.len() > 0))
    gives(@(r === v[0]))
{
    v[0]
}
```

Write proof types as `@(condition)`, witnesses as `value @ proof`, and
permissions as `let x # share = read(ptr) # { own: permission };`.
Quantifiers can break after the binders. Long expressions can break before
binary operators, `by`, `#` and the parts of a rewrite.

A match stays on one line when it fits, including indentation and closing
punctuation. Otherwise each arm gets a line and a trailing comma. Keep the
proof wrapper and comparison with the match header when the arms break.

```proverb
fn choose(value: Option<u32>, fallback: u32) -> (r: u32)
    gives(@(r === match value { Some(x) => x, None => fallback }))
{
    match value { Some(x) => x, None => fallback }
}
```

## Implementation and preservation

- `rules.rs` chooses the separator between sibling nodes in context. This
  distinguishes an infix operator from a prefix, a generic argument or a
  proof annotation. Comment spans are consumed in source order. An inline
  comment stays on the preceding token's line.
- `document.rs` records nested groups and caches their flat display widths.
  Hard lines force a break. Soft gaps flatten to nothing or one space.
  A reverse pass reserves space for suffixes such as a return type or
  semicolon. Each group chooses a layout at its actual starting column.
- `commas.rs` restricts comma handling to specific parsed list kinds.
  The verifier ignores only optional terminal commas in those lists.
- `lib.rs` reparses changed output in the original mode and checks every
  node kind, subtree boundary, token spelling and comment position in
  token order. Rejected input, failed checks and excessive nesting produce
  errors. No import loading, type checking or proof search is needed.

Keep formatting literals, assertions that capture operand text, opaque
attributes and configuration predicates verbatim. The lexer supplies the
shebang and embedded manifest as intact tokens. Line numbers in ordinary
programs can change. For line-sensitive diagnostic annotations, preserve
the original line breaks. To preserve hand-arranged whitespace, put
`// fmt: off` and `// fmt: on` on separate lines around the region.

## Tests

From `compiler/`, run the following commands.

```sh
cargo test -p proverb-fmt -- --nocapture
cargo test -p proverb-driver --test fmt
```

The corpus test tries each source in both parser modes, including generated
files and negative fixtures. For every clean parse it compares normalized syntax dumps
and requires a second format to be identical. It checks that parse failures
produce syntax errors. It never writes the corpus. Add exact examples to
`tests/style.rs` when changing a layout rule.

## Benchmark

Run `cargo bench -p proverb-fmt --bench format` from `compiler/`. This
measures parsing, layout and output validation without disk IO or process
startup. Each case warms up once and prints the median of five batches.
Compare results on the same machine. The generated case uses both canonical
and perturbed source so the latter includes the cost of reparsing.

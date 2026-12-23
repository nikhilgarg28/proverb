# Reading a field off a value that no local holds

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0100 (PR #450)
- **Blocks:** building `f()?.x`
- **Rules:** `values.place.fresh`

## Question

Should Proverb accept
[RFC 0100](../design/rfcs/0100-field-of-a-fresh-value.md), which writes out
the form the owner chose: `e.f` means `{ let t = e; t.f }` when `e` is not a
place?

## Log

### 2026-12-23, form chosen

The owner chose this over allowing only `Copy` fields and over keeping the
form an error, in the project thread "Build try blocks and `?`".

### 2026-12-23, RFC 0100 accepted

The owner accepted [RFC 0100](../design/rfcs/0100-field-of-a-fresh-value.md)
as written, on a decision card at 06:58Z. What is left of the value is
dropped as soon as the field is read, not at the end of the statement as in
Rust.

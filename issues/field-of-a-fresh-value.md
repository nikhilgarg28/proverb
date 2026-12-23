# Reading a field off a value that no local holds

- **Kind:** decision
- **Status:** open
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

# 189. Logical list ranges (proposed)

Proposed by [RFC 0189](../design/rfcs/0189-logical-ranges.md). Inactive
until accepted. The list representation and method are those of
[proposed RFC 0181](https://github.com/nikhilgarg28/proverb/pull/962).

r[logic.index.sublist]
In a logical expression with a receiver of type `List<X>`, a half-open
range index gives another `List<X>`. Where the single implicit projection
of [proposed RFC 0186](https://github.com/nikhilgarg28/proverb/pull/989)
is available, apply that rule once to obtain the receiver. A direct list
wins. Never project its elements. Runtime array and slice places keep
their existing rules.

Let `s` denote the selected list. Endpoints have type `Nat`. Bind the
receiver and written endpoints once, in source order. Supply zero for
an omitted lower endpoint and `s.len()` for an omitted upper endpoint.
The caller owes the following bounds at the selection, even if the
result is unused.

| Selection | Required evidence | Logical value |
|---|---|---|
| `s[i..j]` | `i <= j`, `j <= s.len()` | `s.sublist(i, j)` |
| `s[..j]` | `j <= s.len()` | `s.sublist(0, j)` |
| `s[i..]` | `i <= s.len()` | `s.sublist(i, s.len())` |
| `s[..]` | none | `s` |

The full selection is the original list. No runtime accessor,
permission, range value or optional result is formed. Bounds of an
inner selection refer to the immediately enclosing list. The rule
does not admit an inclusive range.

# 37. Proposed: a proof slot on every primitive operation (RFC 0036)

**Every rule in this chapter is proposed by
[RFC 0036](../design/rfcs/0036-proof-slots.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 6 after `ops.no-test`
([18-proposed-fungible-contracts](18-proposed-fungible-contracts.md)).
They amend three accepted rules, as given at the end of this chapter:
`logic.prove`, `ops.split` and RFC 0028's `syntax.lex.contextual`.

## The form

r[ops.by]
An operation that has an obligation takes its proof after `by`: `e by p`.
Without `by`, the obligation is a hole (`logic.hole`), as today, and
`by _` means the same as no `by`. `p` is one of:

- a postfix expression: a name, a path, a field or tuple projection
  (`h.0`), a call or method call (`lem(x)`, `h.sym()`), or something in
  parentheses or braces, whose value is a proof;
- `_`;
- `compute` or `linear`, to name one procedure (`logic.prove.procedure`).

A call's `#` entries in `p` belong to that call (`fn.contract.explicit`).
A proof given with `by` is checked by the kernel; no search runs for that
obligation.

```
fn sum(a: u32, b: u32, fits: @(a + b < pow2(32))) -> u32 {
    a + b by fits                       // the proof is `fits`; nothing is searched
}

fn half(n: u32, d: u32) -> u32 needs(@(d != 0)) {
    n / d                               // a hole, found from `needs`
}

fn mid(lo: u32, hi: u32) -> u32 needs(@(lo <= hi)) {
    lo + (hi - lo) / 2 by linear        // one named procedure, for the `+`
}
```

r[ops.by.where]
`e by p` is written where an expression ends: as a statement, as the
right side of `let`, `=` or a compound assignment, after `return` or
`break`, as an argument or element in a list, as a block's tail, or in
parentheses. After `p` comes `;`, `,`, `)`, `]` or `}`, and nothing
else. So `(a + b by h) > c` compares the proved sum, and `a + b by h > c`
is an error, P0021, that suggests the parentheses. A `by` after `e by p`
is the same error: `p` proves `e`, and nothing is left for a second
proof. In the head of an `if`, `while`, `for` or `match`, `e by p` is in
parentheses.

r[ops.by.target]
`p` proves the outermost operation of `e`. Operations inside `e` are
holes, unless one is in parentheses with its own `by`. A compound
assignment is the one exception: in `x op= e by p`, `p` proves the
`op=`, and an operation inside `e` takes its own `by` in parentheses.

```
a + b + c by h               // h for (a + b) + c; a + b is a hole
(a + b by h1) + c by h2      // h1 for the inner +, h2 for the outer
let s = a + b by h;          // h for the +
i += 1 by h;                 // h for the +=
x += (a * b by h1) by h2;    // h1 for the *, h2 for the +=
lo <= (i + 1 by h) < n       // in a comparison chain, in parentheses
```

r[ops.by.place]
When `e` is a place expression that ends in an indexing, `(e by p)` is
the same place, and `p` proves the indexing. It may be assigned, borrowed
or projected like `e`.

```
(xs[i] by h) = v;
let r = &mut (xs[i] by h);
(xs[i] by hi) += 1 by ha;    // hi for the index, ha for the +=
let s = &(xs[a..b] by h);
```

r[ops.by.inner]
The holes of operations inside `e` may use the proposition that `p`
proves, as well as the facts in scope; the proof itself enters no scope
after `e`. So `a + b + c by lemma(a, b, c)` finds the inner
`a + b < pow2(32)` from the lemma's statement, on an unsigned type. On a
signed type the inner sum does not follow from the outer one
(`i32::MAX + 1 + -1`), and the inner operation needs its own fact or
`by`.

## Which operations

r[ops.by.ops]
`by` is the proof slot of the built-in operations on built-in types, the
operations that are primitives of the core:

| Operation | Obligation |
|---|---|
| `a + b`, `a - b`, `a * b`, `-a` on integers | The result is a value of the type (`ops.no-test`) |
| `a << n` on integers | The result is a value of the type (`ops.int.bits`, RFC 0033) |
| `a / b`, `a % b` on integers | `b != 0`; on a signed type also that the result is a value of the type |
| `x as T`, where `T` does not hold every value of the source type | `x` is a value of `T` (`ops.as.value`) |
| The compound assignments `+=`, `-=`, `*=`, `/=`, `%=`, `<<=` on integers | Those of the operation they assign |
| `v[i]`, `v[a..b]`, `v[a..=b]`, `v[..b]`, `v[a..]`, where `v` is an array `[T; N]` or a slice `[T]`, or a reference to one | The index or range is in bounds |
| `prove!(P)` | `P` (`logic.prove`) |

Every other operation with an obligation is a call of a library member
whose `needs` states it: indexing any other type (`ops.index`), slicing a
`str`, and an operator on a type that is not built in. Its operator form
searches for the proof. The explicit form is the method call with `#`
(`fn.contract.explicit`), as `v.index(i) # (h)` with the `Index` member
of RFC 0037. `by` after such an operation is an error, P0323, whose help
gives the method form. `by` after an operation with no obligation is the
same error: a comparison, `&`, `|`, `^`, `>>`, `!`, a borrow, `v[..]`,
logical arithmetic, a call, a field access, a literal, or a place that
does not end in an indexing.

## The obligations

r[ops.by.prop]
Each operation owes exactly one proposition, stated over its operands'
models: an unsigned integer's model is a `Nat`, a signed one's an `Int`.
`by p` is accepted when the type of `p` is that proposition up to
evaluation, as for an explicit `needs` entry (`fn.contract.explicit`).
Evaluation unfolds `pow2` of a numeral and the constants `T::MIN` and
`T::MAX` of a type of fixed width. It does not unfold `usize::BITS` or
`isize::BITS`, which depend on the target, so a proof about `usize` is
stated with `usize::BITS`. The error for a proof of another proposition
gives the exact one. In the tables `W` is the width of the type: `8` ..
`128` for a type of fixed width, `usize::BITS` for `usize` and `isize`.

| Operation | Unsigned `T` | Signed `T` |
|---|---|---|
| `a + b` | `a + b < pow2(W)` | `-pow2(W - 1) <= a + b && a + b < pow2(W - 1)` |
| `a - b` | `b <= a` | `-pow2(W - 1) <= a - b && a - b < pow2(W - 1)` |
| `a * b` | `a * b < pow2(W)` | `-pow2(W - 1) <= a * b && a * b < pow2(W - 1)` |
| `-a` | not defined | `a != -pow2(W - 1)` |
| `a << n` | `a * pow2(n) < pow2(W)` | `-pow2(W - 1) <= a * pow2(n) && a * pow2(n) < pow2(W - 1)` |
| `a / b` | `b != 0` | `b != 0 && !(a == -pow2(W - 1) && b == -1)` |
| `a % b` | `b != 0` | `b != 0 && !(a == -pow2(W - 1) && b == -1)` |

For `x as T` from a source type `S`, only the clauses that can fail are
owed, where `W` is the width of `T`:

| `S` | `T` | Obligation |
|---|---|---|
| Unsigned | Unsigned, narrower | `x < pow2(W)` |
| Unsigned | Signed, not wider | `x < pow2(W - 1)` |
| Signed | Unsigned, not narrower | `0 <= x` |
| Signed | Unsigned, narrower | `0 <= x && x < pow2(W)` |
| Signed | Signed, narrower | `-pow2(W - 1) <= x && x < pow2(W - 1)` |

For an array or slice `v`, with `v.len()` its length (`N` for `[T; N]`):

| Operation | Obligation |
|---|---|
| `v[i]` | `i < v.len()` |
| `v[a..b]` | `a <= b && b <= v.len()` |
| `v[a..=b]` | `a <= b + 1 && b < v.len()` |
| `v[..b]` | `b <= v.len()` |
| `v[a..]` | `a <= v.len()` |

r[ops.by.operands]
The proposition names each operand by its meaning in logic. A place, a
literal and a constant mean their model (`logic.capture`), and `*r` of a
reference is a place. `v.len()` of an array or slice means its length.
An operand that is itself a built-in operation means its exact result in
logic: `a + b` as an operand means the sum `a + b`, which is what the
inner operation gives (`ops.result-facts`). So the obligation of the outer
`+` in `a + b + c` is `a + b + c < pow2(32)`, on `u32`. Any other operand,
such as a call, a `Deref` dereference or a block, and an index base that
is one, has no name in logic. An explicit proof term for an operation on
it is an error, P0324, that suggests binding it to a local first; a named
procedure is allowed there.

## Meaning and errors

r[ops.by.result]
An operation given its proof by `by` gives the same facts as one whose
obligation was found (`ops.result-facts`). The proof is logical: it is
not evaluated at run time and compiles to nothing.

r[ops.by.search]
When an obligation without `by` is not found, the error, P0312, gives the
proposition and its help names the ways to meet it: a proof with `by`, a
fact from `needs` or `assert`, and, for the operations of `ops.no-test`,
the form that takes an assurance (`a.add<Asserted>(b)`). The messages of
P0021, P0312, P0323 and P0324 speak of the operation and the proposition
in the terms of the source.

## Amended rules

`logic.prove`: its last sentence, "`by` is written only after
`prove!(...)`", becomes "`prove!(P)` is an operation whose obligation is
`P`; `by` gives it a proof as for any operation (`ops.by`)."

`ops.split`: the proved obligations of indexing, slicing, division,
remainder and shifts are stated exactly by `ops.by.prop`.

`syntax.lex.contextual` (RFC 0028): "`by` after `prove`" becomes "`by`
after an expression in the positions of `ops.by.where`".

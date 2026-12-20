# RFC 0092: Automatic receiver lending

- **Status:** draft
- **Issue:** issues/receiver-lending.md
- **Supersedes:** none

## Summary

```
let total = xs.iter().map(|x| x.price).sum();
for pair in xs.iter().zip(ys.iter()) { visit(pair); }
```

A method may need a scoped receiver. If ordinary lookup finds no
matching receiver, try a canonical shared loan, then an exclusive loan.
The [chapter 92 proposal](../../spec/92-proposed-receiver-lending.md)
inserts ordinary `using` blocks. No entry syntax, implicit argument
conversion, field adjustment or capture conversion is introduced.
The examples illustrate library APIs, without claiming that they ship.

## Motivation

A caller reducing an iterator to a number needs the collection held
until the reduction finishes. A caller retaining the iterator across
statements should be able to see its loan. Both cases already have
a meaning in terms of [RFC 0030](0030-using-blocks.md).

```
using xs.lend() as r {
    let mut it = r.iter();
    consume_next(&mut it);
    consume_next(&mut it);
}
```

## Design

### Which method wins?

| Priority | Search |
|---|---|
| 1 | Receiver's own ordinary candidates, then existing dereference lookup |
| 2 | Ordinary lookup on the inside of the shared lending scope |
| 3 | Ordinary lookup on the inside of the exclusive lending scope if writable |

A wrong argument or unprovable contract on a selected method is its
own error. Never use proof search as overload resolution. There is one
lending adjustment per written dot. For example, `r.iter()` on an
existing matching handle uses the original key. `xs.into_iter()` keeps
its ordinary ownership transfer. `&p` in argument position keeps its mode.

Use the canonical language protocols `Lend::lend`, `LendMut::lend_mut`
and `Scope`. Following [D77](../decisions/scope-lend-via-trusted-accessors.md)
and [PR 307](https://github.com/nikhilgarg28/proverb/pull/307), each
accessor yields a scope place. Read its type S from the selected
signature. The proposed compiler hook projects `S::Inside<k>` at the
entry's key using the indexed associated type rules of
[PR 321](https://github.com/nikhilgarg28/proverb/pull/321). No new
associated type on Lend is needed. The compiler never tests for `Ref`,
`Alive`, `Vec` or an iterator method's spelling. Preserve the standard
derived implementations. This draft grants no new user-defined blanket
implementation or automatic resource acquisition protocol.

### Evaluation order

```
combine(prepare(), xs.iter().zip(ys.iter()).count(), finish())
```

For value operands the expansion is schematically

```
let a = prepare();
let b = using xs.lend() as rx {
    let left = rx.iter();
    using ys.lend() as ry {
        left.zip(ry.iter()).count()
    }
};
combine(a, b, finish())
```

Evaluate `prepare` before either loan. Construct the left iterator before
lending `ys`. Finish the zip and release both holds before `finish`.
The compiler preserves original operand modes, drop order and temporary
lifetimes when saving earlier evaluations. An untaken right operand of
`&&` performs no entry. A failed `?` unwinds exactly the scopes it leaves.

### Loop and pattern consumers

```
for x in xs.iter() { visit(x); }
```

becomes

```
using xs.lend() as r {
    for x in r.iter() { visit(x); }
}
```

Then apply ordinary iterator selection, `next`, `step`, `within` and
its laws. A `continue` keeps the iterator's scope. On `break` destroy
the iterator before releasing the collection. Similarly, a `match`
over `xs.iter().next()` can use a borrowed item inside the matching arm.
Returning that item out of the fresh scope fails.

A plain `let it = xs.iter();` cannot retain a fresh loan. Suggest the
explicit block in the motivation. The existing `for x in &xs` shorthand,
`&mut` collection head and named in-place iterator rules stay intact.
This RFC does not reinterpret a place argument or require a blanket
identity implementation of IntoIterator.

## Rules

| Rule | Examples |
|---|---|
| `ops.receiver.lend` | `litmus-packages/receiver-lending/shared.accept.json`, `litmus-packages/receiver-lending/exclusive.accept.json`, `litmus-packages/receiver-lending/immutable.reject.json`, `litmus-packages/receiver-lending/direct-wins.accept.json`, `litmus-packages/receiver-lending/no-retry.reject.json` |
| `ops.receiver.only` | `litmus-packages/receiver-lending/shared.accept.json`, `litmus-packages/receiver-lending/argument.reject.json`, `litmus-packages/receiver-lending/capture-free.accept.json` |
| `elab.receiver.order` | `litmus-packages/receiver-lending/siblings.accept.json`, `litmus-packages/receiver-lending/earlier.accept.json`, `litmus-packages/receiver-lending/later-conflict.reject.json` |
| `elab.receiver.extent` | `litmus-packages/receiver-lending/siblings.accept.json`, `litmus-packages/receiver-lending/chain.accept.json`, `litmus-packages/receiver-lending/escape.reject.json` |
| `elab.receiver.exit` | `litmus-packages/receiver-lending/chain.accept.json`, `litmus-packages/receiver-lending/escape.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Candidate lookup uses the written receiver type, visible traits and indexed associated types. |
| Contracts, logic and proofs | The generated block has ordinary entry facts, pinned permissions and exit checks. No invisible global evidence. |
| Ownership and permissions | One hold per adjustment. No key escapes by result, capture, proof or assignment. |
| Erasure and runtime behavior | Same operations as the explicit block, no runtime lookup. Do not assume a scope has no effects. |
| Modules, compilation and caching | Record earlier negative lookup results and chosen accessor, scope and method evidence. One bounded pair of extra searches per unresolved dot. |
| C interoperability | No adjustment at an extern boundary or in a function pointer. |
| Diagnostics | Point at the original receiver and escaping use. Show a written using block for a longer loan. |
| Trust model and Lean model | Reuse existing holds and Scope operations. Check the explicit expansion without adding trusted primitives. |

## Alternatives

A general Into search would need to enumerate possible targets before
method resolution. Per-method opt-in duplicates the explicit receiver
type. A full-statement loan unnecessarily holds `xs` across later operands.
Last-use analysis across statements obscures the scope of cleanup.
General `.access` and automatic entry on arbitrary scope values are
deferred. A lock or transaction still needs an explicit `using` block.

## Prior art

[Rust method lookup](https://doc.rust-lang.org/reference/expressions/method-call-expr.html)
adjusts receivers through borrowing and dereferencing. Here a library
scope defines the held value, key, facts and exit.

## Unresolved questions

[Lookup and boundary choices](../../issues/receiver-lending.md) identify
what blocks acceptance. Verify both canonical accessors and indexed
projections first. Compare explicit and expanded Core under Lean and
the Rust checker, then exercise both compilation profiles. Include
competing candidates, side-effect order, early exits, empty iterators
and a mutation immediately after a reduction. Measure failed lookups
and edit invalidation against explicit blocks before enabling the rule.

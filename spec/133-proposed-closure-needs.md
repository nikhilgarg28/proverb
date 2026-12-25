# 133. Closures that say what they need

[RFC 0133](../design/rfcs/0133-closures-with-needs.md) proposes these rules,
and none is implemented. They add to
[chapter 123](123-proposed-closure-lists.md), which says what a closure lists.
The table at the end names what changes. Closures here are run-time closures.

r[syntax.closure.needs]
A closure may have a `needs` block after its parameters and its result type.
Its body is then a block:

```
closure = captures? "|" list(pattern (":" type)?) "|" ("->" type)? (needs block | expr)
```

`needs` stays an ordinary name. It starts this block only where it stands
directly after the header and the closing parenthesis of its list is followed
by `{`. Otherwise it is part of the body.

r[fn.closure.needs]
An entry of the block is a mode and a `Fungible` type, with
or without a name, as an entry of a function's `needs` is. It is not a
proposition; a fact is listed ([fn.capture.fact](123-proposed-closure-lists.md)). The
closure holds nothing for an entry. Each call of the closure supplies it, by
the rules for a call of a function with that `needs`
([fn.contract.find](18-proposed-fungible-contracts.md)), and lends it for that
call only. In the body the entry is found, or used by its name, as in a
function's body. A closure with entries is stored, copied, moved and dropped
as its captures allow.

r[fn.closure.needs.about]
The type of an entry mentions no parameter of the closure. Each local that it
mentions has an entry by name in the capture list, which is neither `mut x`
nor `&mut x`. The type is about that captured value.

r[fn.closure.needs.type]
Where a closure implements the one method of a trait, each of its entries is one that the
method's own `needs` has, or belongs to an associated type `N` for which the method has
`needs(&N)`. `N` is `()` if no entry belongs to it, the type of the entry if
one does, and otherwise the tuple of their types in order. Those entries have the mode
that the method gives `N`. An entry that is neither is an error. A closure
type `|A| -> R` has no `needs`, so a closure with entries is not one, and does
not become a function pointer.

```
trait Mapper<A> {
    type Needs: Fungible;
    type Output;
    fn apply(&mut self, x: A) -> Output needs(&Needs);
}

using<k> limit.lend() as r {
    // Needs = Alive<k>
    n = (0u32..9).filter([r] |x| needs(&Alive<k>) { x < r.get() }).count();
}
```

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `syntax.closure.direct` (chapter 91) | `closure` is the grammar above, with the capture list of chapter 123. |
| `fn.capture.all` (chapter 123) | "Among the closure's parameters, its entries and what the body itself introduces" also has the entries of its `needs`. |
| `fn.closure.move.needs` (chapter 4) | Chapter 123 lets the rule go and makes `Needs` `()`. Instead `Needs` is what `fn.closure.needs.type` says. Nothing is taken from the body. |
| `elab.capture.environment` (chapter 91) | "A stored callable borrows its ambient shared requirements at each invocation" is said of the entries of its `needs`. |
| `fn.closure.type` (chapter 4) | No change. A closure type still has no contract blocks. |

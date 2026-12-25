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
by `{`. Otherwise it is part of the body. In the head of a `match`, `if`,
`while`, `for` or `using`, outside parentheses and brackets, it never starts one,
because the `{` there begins the block of that construct.

r[fn.closure.needs]
An entry of the block is a mode and a `Fungible` type, with
or without a name, as an entry of a function's `needs` is. It is not a
proposition; a fact is listed ([fn.capture.fact](123-proposed-closure-lists.md)). The
closure holds nothing for an entry. Each call of the closure supplies it, by
the rules for a call of a function with that `needs`
([fn.contract.find](18-proposed-fungible-contracts.md)). In the body the
entry is found, or used by its name, as in a function's body. A closure with entries
is stored, copied, moved and dropped as its captures allow.

r[fn.closure.needs.about]
The type of an entry may name types, generic parameters and keys that are in scope. It
mentions no parameter of the closure and no other local. A key that it names
is part of the closure's type, so the closure stays where that key does, also if
it captures nothing.

r[fn.closure.needs.method]
Where a closure implements the one method of a trait, what the method's own
`needs` states, a permission or a fact, is available in the body without an
entry, as the method's parameters are. An entry may repeat such a permission
to name it. The entries below are the others.

r[fn.closure.needs.type]
The method takes the closure's entries as an associated type `N`, with `needs(N)`,
`needs(&N)` or `needs(&mut N)`. An entry belongs to the `N` that the method takes in the entry's mode. It is
an error if there is none, or more than one. If the bound that the closure is checked
against states `N`, each entry is found in that type by the rules of a call.
Otherwise `N` is `()` without entries, the type of a single entry, and else
the tuple of the entries' types in order.

r[fn.closure.needs.lent]
A closure type `|A| -> R` has no `needs`. An argument for a parameter of a
closure type may still be a closure with entries. The call that passes it finds each
entry, as a call of the closure would there, and borrows it until it returns,
as an argument in that mode is borrowed. The function that receives the
closure calls it without them. An entry taken by value is refused there. A closure
with entries does not become a function pointer.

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
| `fn.closure.type` (chapter 4) | A closure type still has no contract blocks. An argument for one may have entries, by `fn.closure.needs.lent`. |

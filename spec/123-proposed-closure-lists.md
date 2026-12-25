# 123. Proposed: closures list everything they use

[RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md) proposes these
rules. None is implemented. They build on the capture list of
[chapter 91](91-proposed-direct-captures.md) and replace the parts of it that
the table at the end names. Closures here are run-time closures. Logic and
proof lambdas and quantifiers keep their own rules.

r[syntax.capture.entry]
*(proposed, RFC 0123)* The entry of a capture list is

```
capture = ("&" | "&" "mut")? "self" | "mut" (name | "self") | type
```

where the type may have a mode before it, `&` or `&mut`, as in an unnamed
entry of `needs`. The entries `x`, `&x` and `&mut x` are of this form too. A
bracketed list is a capture list when a complete `|..|` parameter header
follows its closing bracket, whatever the entries are
(`syntax.closure.direct`).

r[fn.capture.entry]
*(proposed, RFC 0123)* An entry, after its mode, that is a single name is the
local of that name if there is one. Otherwise the entry is a type. An entry
that is neither is an error, and so is a type after `mut`.

r[fn.capture.all]
*(proposed, RFC 0123)* The body of a closure uses nothing local from around
the closure except what the list has an entry for. This holds for run-time
values, permissions, proofs and other logical values. A call in the body finds
its permissions, and a proof hole finds its facts, among the closure's
parameters, its entries and what the body itself introduces. A closure in the
body lists from those in turn. Items, the generic parameters of the enclosing
function and the keys of `using` blocks are not listed. No list means an empty
list.

r[fn.capture.by-type]
*(proposed, RFC 0123)* In an entry `T`, `&T` or `&mut T` whose `T` is a type,
`T` is `Fungible`. In the body its value is found by its type, as an unnamed
entry of a function's `needs` is. `T` and `&mut T` take a value from the scope
around the closure, chosen as for an entry of a call's `needs`
([fn.contract.find.choice](18-proposed-fungible-contracts.md)), and are then
what an entry that names that value would be.

r[fn.capture.by-type.shared]
*(proposed, RFC 0123)* An entry `&T` whose `T` is a type captures nothing.
Each call of the closure borrows a `T`, shared, that is in scope where the
call is, as if the closure had it in its `needs`. Where the closure is passed
to a parameter of closure type, the call it is passed to makes the borrow, for
as long as that call lasts. Where it is passed to a type parameter, `T` is
part of the associated `Needs` of the trait
([fn.closure.move.needs](04-functions.md)), and a trait whose method has none
is an error. So the closure may be stored, and the value is free between
calls. The same `&T` twice in one list is an error.

r[fn.capture.about]
*(proposed, RFC 0123)* Each local that the type of an entry mentions, or the
proposition of a proof entry, has an entry by name before it, which is neither
`mut x` nor `&mut x`. Inside the closure the type is about that entry. An
entry `&T` that captures nothing mentions no run-time local.

r[fn.capture.fact]
*(proposed, RFC 0123)* `@(P)` is a fact. `P` is proved where the closure is
written, about the values the entries have there, as a hole there is. It is
known in the body at every call. A proof `h` captured by name is the entry
`@(P)`, for the `P` that `h` proves, with `h` as its proof and its name. It is
an error if a local that `P` mentions has another value by then than the one
`h` is about. `&` and `&mut` before a proof type are errors.

```
fn both(f: |u32| -> bool) -> bool { f(1) && f(2) }

fn below(limit: &u32) -> bool {
    let mut ok = false;
    using<k> limit.lend() as r {
        ok = both([r, &Alive<k>] |x| x < r.get());
    }
    ok
}

fn sum(xs: &[u32; 4], i: usize) -> u32 needs(@(i < 4)) {
    apply([&xs, i, @(i < 4)] |x| xs[i].wrapping_add(x))
}
```

## Applying the patch

| Existing rule | Change on acceptance |
|---|---|
| `syntax.closure.direct` (chapter 91) | `capture` is the grammar above, so a type or a path is a capture form. |
| `fn.capture.names` (chapter 91) | An entry names a local or gives a type. |
| `fn.capture.names` (chapter 91), its last sentences | "Erased evidence and ambient call requirements are separate" goes. Both are listed. |
| `fn.capture.mode` (chapter 91) | "Every entry takes effect" holds for `&T` too, in that each call borrows it whether or not the body uses it. |
| `fn.capture.storage` (chapter 91) | "A direct borrow" is an entry `&x`, `&mut x` or `&mut T`. An entry `&T` doesn't make the closure second-class. |
| `elab.capture.environment` (chapter 91) | The requirements a closure borrows at each call are those listed, not inferred from its body. |
| `elab.capture.facts` (chapter 91) | The facts carried into the body are the entries, not whatever the body turns out to need. |
| `fn.closure.move.needs` (chapter 4) | `Needs` is the tuple of the `T` of the entries `&T`, in the order of the list. |

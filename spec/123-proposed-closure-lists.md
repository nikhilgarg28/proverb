# 123. Closures list everything they use

[RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md) gives these
rules. It was accepted on 2026-12-25 and none is implemented. They build on the capture list of
[chapter 91](91-proposed-direct-captures.md) and replace the parts of it that
the table at the end names. Closures here are run-time closures. Logic and
proof lambdas and quantifiers keep their own rules.

r[syntax.capture.entry]
The entry of a capture list is

```
capture = ("&" | "&" "mut")? "self" | "mut" (name | "self") | type
```

where the type may have a mode before it, `&` or `&mut`, as in an unnamed
entry of `needs`. The entries `x`, `&x` and `&mut x` are of this form too. A
bracketed list is a capture list when a complete `|..|` parameter header
follows its closing bracket, whatever the entries are
(`syntax.closure.direct`).

r[fn.capture.entry]
An entry, after its mode, that is a single name is the
local of that name if there is one. Otherwise the entry is a type. An entry
that is neither is an error, and so is a type after `mut`.

r[fn.capture.all]
The body of a closure uses nothing local from around
the closure except what the list has an entry for. This holds for run-time
values, permissions, proofs and other logical values. A call in the body finds
its permissions, and a proof hole finds its facts, among the closure's
parameters, its entries and what the body itself introduces. A closure in the
body lists from those in turn. Items, the generic parameters of the enclosing
function and the keys of `using` blocks are not listed. No list means an empty
list.

r[fn.capture.by-type]
In an entry `T`, `&T` or `&mut T` whose `T` is a type,
`T` is `Fungible`. The entry takes a value from the scope around the closure,
chosen as for an entry of a call's `needs`
([fn.contract.find.choice](18-proposed-fungible-contracts.md)), and is then
what an entry that names that value would be. So `&T` and `&mut T` borrow it
from where the closure is written for as long as the closure lives, and no
call of the closure borrows anything that its list doesn't show. In the body
the value is found by its type, as an unnamed entry of a function's `needs`
is.

r[fn.capture.about]
Each local that the type of an entry mentions, or the
proposition of a proof entry, has an entry by name before it, which is neither
`mut x` nor `&mut x`. Inside the closure the type is about that entry.

r[fn.capture.fact]
`@(P)` is a fact. `P` is proved where the closure is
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
| `fn.capture.storage` (chapter 91) | "A direct borrow" is an entry `&x`, `&mut x`, `&T` or `&mut T`. |
| `elab.capture.environment` (chapter 91) | A closure has no requirements of its own. What its body needs is in the list. |
| `elab.capture.facts` (chapter 91) | The facts carried into the body are the entries, not whatever the body turns out to need. |
| `fn.closure.move.needs` (chapter 4) | The rule goes. A closure's `Needs` is `()`, and a permission its body borrows is an entry. |

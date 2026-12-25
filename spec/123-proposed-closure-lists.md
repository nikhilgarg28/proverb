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
parameters, its entries and what the body itself introduces. Items and the
generic parameters of the enclosing function are not local values and are not
listed. No list means an empty list.

r[fn.capture.by-type]
*(proposed, RFC 0123)* An entry `T`, `&T` or `&mut T` whose `T` is a type takes
a value of that type from the scope around the closure. `T` is `Fungible` and
not a proof type. The value is chosen as for an entry of a call's `needs`
([fn.contract.find.choice](18-proposed-fungible-contracts.md)), and none in
scope is an error. It is then captured as an entry that names a local of that
mode would be, is held for as long, and enters the body as an unnamed
permission does. An entry takes effect even where the body doesn't use it.

r[fn.capture.fact]
*(proposed, RFC 0123)* `@(P)` is a fact. `P` is proved where the closure is
written, as a hole there is, and is known in the body at every call. Each
local that `P` mentions has an entry before it, and inside the closure `P` is
about that entry. No entry that `P` mentions may be one that the closure can
change, `mut x` or `&mut x`: `P` would have to hold at every call, and nothing
proves that. The same two conditions apply to a proof captured by name.

r[fn.capture.stored]
*(proposed, RFC 0123)* Where a closure is passed to a type parameter, for a
trait whose method has `needs(&Needs)` for an associated type `Needs`, an
entry `&T` whose `T` is a type is not captured. It makes `T` part of
the closure's `Needs`, and each call of the method borrows a `T` that is in
scope there. `Needs` is the tuple of these types, in the order of the list. An
entry `&x` still borrows the one place `x`, and an entry `&mut T` one value
of `T`, so neither can be stored.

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
| `elab.capture.environment` (chapter 91) | The requirements of a stored closure are those listed, not inferred from its body. |
| `elab.capture.facts` (chapter 91) | The facts carried into the body are the entries, not whatever the body turns out to need. |
| `fn.closure.move.needs` (chapter 4) | `Needs` is what the list says, by `fn.capture.stored`. |

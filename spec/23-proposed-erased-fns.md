# 23. Proposed: erased functions (RFC 0023)

**Every rule in this chapter is proposed by
[RFC 0023](../design/rfcs/0023-erased-fns.md). None is accepted and none is
implemented.** If the RFC is accepted, the `fn.erase` rules move to chapter
4, `core.check.erase` moves to chapter 13, and the existing rules listed at
the end of this chapter are revised or withdrawn as it says. The rules
name roots ([perm.root](18-proposed-fungible-contracts.md)), which RFC 0003
introduces.

## Marking a function erased

r[fn.erase]
A function marked `#[attr(Erase)]` is *erased*. A call of it is an action
in the program's order, like any call, and the caller learns only what its
contract says. No call of it is compiled: it has no runtime effect, and a
program that calls it runs as the same program with the call removed. A
function that is not marked is never erased, whatever its signature and
body. The marker is open to every package. A trait member may be marked;
an implementation of a marked member is marked, and an implementation of a
member that is not marked is not.

```
impl<C: ?Discard + Charter, prior: Asset<C>, old: C> Deed<C>(prior, old) {
    #[attr(Erase)]
    pub trusted "Split separates a combined stake" fn split(a: C, b: C)
        needs(Deed<C>(prior, C::join(a, b)))
        gives(Deed<C>(prior, a), Deed<C>(prior, b));
}

#[attr(Erase)]
fn halves<C: ?Discard + Charter, x: Asset<C>>(a: C, b: C)
    needs(Deed<C>(x, C::join(a, b)))
    gives(Deed<C>(x, a), Deed<C>(x, b))
{
    Deed::split(a, b);
}
```

r[fn.erase.signature]
An erased function's parameters and results are all logical, and so are
the types its `needs` and `gives` entries have. No entry of its `needs` or
`gives` is a root ([perm.root](18-proposed-fungible-contracts.md)), in any
mode. It has no address: `fn.pointer.from` does not apply to it, and no
closure is made from it. A marked function whose signature breaks this
rule is rejected.

r[fn.erase.body]
The body of an erased function returns on every path and has no effect. It
contains no loop and no `abort`, and it calls no import and no function that
is not erased. It may call pure logic fns and erased functions declared
before it in its package, or in packages it depends on; so it is never
recursive, directly or through another. A trusted erased function has no
body, and this rule does not apply to it: what it asserts is its contract,
as for any trusted declaration ([trust.base](11-trust-and-c.md)). A marked
function whose body breaks this rule is rejected.

r[fn.erase.call]
A logical value an erased function returns is bound to a new name where the
call stands. The name is not equal to the call, and nothing is known of it
except what the function's `gives` block says. Two calls with equal
arguments are two actions; no rule identifies them.

r[fn.erase.generated]
A permission record `perm Name(indices) { values; fields }`
([perm.record](08-permissions.md)) declares three erased functions:
`Name::new`, which takes the values and the fields' permissions and gives
the record with a proof that its snapshot holds the values; `Name::open`,
which takes the record and gives its fields at the values of its snapshot;
and `Name::cast`, which takes the record at indices `is` and a proof that
`is` equals `js`, and gives it at `js`. They are trusted declarations of the
specification, as the deed rules are.

## The core

r[core.check.erase]
A function signature in the core carries whether the function is erased
([core.syntax.functions](13-core.md)). The core checks an erased signature
and body as [fn.erase.signature](#marking-a-function-erased) and
[fn.erase.body](#marking-a-function-erased) say, on core syntax: every
parameter type is a logical type, the result is `()` or logical, no `needs`
or `gives` entry is a root, the body has no `loop` and no `abort`, and each
call in it names an erased function declared before. A call of an erased
function is checked as any call ([core.check.call](13-core.md)), and its
logical results are bound to fresh variables. Run-time semantics skips it.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `logic.fn.kinds` | A logic fn is always pure: no permission appears in its parameters, results, `needs` or `gives`. A call of it is a term. What took a permission becomes an erased function |
| `logic.fn.step.results` | Withdrawn; [fn.erase.call](#marking-a-function-erased) states it for erased functions |
| `logic.fn.step.calls` | Withdrawn. A pure logic fn calls no erased function |
| `core.syntax.steps`, `core.check.step` | Withdrawn, with the core statement `step`. The deed rules, the functions a permission record declares ([fn.erase.generated](#marking-a-function-erased)) and every former permission step are erased functions, called by the core's one call form |
| `core.syntax.functions` | The signature gains the flag of [core.check.erase](#the-core) |
| `core.check.enter.deed` | "It is never an argument of a `jump`, `continue`, `break`, `return` or `step`" becomes "of a `jump`, `continue`, `break` or `return`, or of a call of an erased function, in any mode" |
| `perm.rules` and the deed rules of chapter 8 | Declared `#[attr(Erase)] pub trusted fn`; their signatures are unchanged except that each permission moves to `needs` or `gives` |
| `perm.fungible` (RFC 0003) | `Fungible::same` is an erased member: its arguments may be permissions |
| `mem.trusted` and the permission steps of chapter 9 | Erased functions, trusted or defined |
| `logic.unfold` (RFC 0008) | Unchanged in substance: an erased function, like a permission step before it, is never unfolded |

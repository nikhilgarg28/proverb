# 23. Proposed: erased functions (RFC 0023)

**Every rule in this chapter is from
[RFC 0023](../design/rfcs/0023-erased-fns.md), which the owner accepted on
2026-12-09. None is implemented yet.** The `fn.erase` rules are to move to
chapter 4 and `core.check.erase` to chapter 13, and the existing rules
listed at the end of this chapter are revised or withdrawn as it says. The rules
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
the types its `needs` and `gives` entries have; its result is never `!`. A
root ([perm.root](18-proposed-fungible-contracts.md)) appears in its
parameters, `needs` or `gives` only borrowed by `&`, and nowhere by value
or by `&mut`. A type parameter or associated type that may be a root counts
as one. It has no address: `fn.pointer.from` does not apply to it, and no
closure is made from it. A marked function whose signature breaks this
rule is rejected.

r[fn.erase.body]
The body of an erased function returns on every path and has no effect.
Every local it declares is erasable: of a logical type, of type `()`, or a
struct whose fields all are erasable; and every place it names is one of
these. It contains no loop and no
`abort`, reads no static, makes no closure, takes no function's address,
calls no import, no accessor and no function that is not erased, and drops
no value that has drop glue. It may call pure logic fns and erased
functions. The calls among a program's erased functions form no cycle, a
call of a trait member counting as a call of each of its implementations;
so no erased function is recursive, directly, through another or through a
trait. A trusted erased function has no body, and this rule does not apply
to it: what it asserts is its contract, as for any trusted declaration
([trust.base](11-trust-and-c.md)). A marked function whose body breaks
this rule is rejected.

r[fn.erase.call]
A call of an erased function is not a term: it cannot appear in a
proposition or a type, and no logic fn calls one. A logical value it
returns is bound to a new name where the call stands; nothing is known of
it except what the function's `gives` block says. Two calls with equal
arguments are two actions.

r[fn.erase.generated]
A permission record `perm Name(indices) { fields }`
([perm.record](08-permissions.md)) declares three erased functions:
`Name::new`, which takes its logical fields as values and its permission
fields from `needs`, and gives the record with a proof that its snapshot
holds the values; `Name::open`, which takes the record and gives its
permission fields at the values of its snapshot; and `Name::cast`, which
takes the record at indices `is` and a proof that `is` equals `js`, and
gives it at `js`. A bodiless primitive permission `perm Name(indices);`
declares `Name::cast`. They are trusted declarations of the
specification, as the deed rules are. Any other logical struct or enum
that holds a permission is built and taken apart as any value is, by the
core's struct and variant forms, `unpack`, `pack` and `case`.

## The core

r[core.check.erase]
A function signature in the core carries whether the function is erased
([core.syntax.functions](13-core.md)). The core checks an erased signature
and body as [fn.erase.signature](#marking-a-function-erased) and
[fn.erase.body](#marking-a-function-erased) say, on core syntax: every
parameter and local has a logical type, the result is `()` or logical, a
root appears only by `&`, the body has no `loop`, no `abort`, no static, no
function address and no `drop`, every call in it names an erased function,
and the program's erased functions, with a trait member standing for each
of its implementations, call each other with no cycle. A call of an erased
function is checked as any call ([core.check.call](13-core.md)), and its
logical results are bound to fresh variables. Run-time semantics skips
it.

## Existing rules this chapter would revise

The owner accepted RFC 0023 on 2026-12-09, so these revisions are in force.
Where a rule named below still shows its earlier text in its own chapter,
the revision here governs until that chapter is rewritten to match.

| Rule | Revision |
|---|---|
| `logic.fn.kinds` | A logic fn is always pure: no permission appears in its parameters, results, `needs` or `gives`. A call of it is a term. What took a permission becomes an erased function |
| `logic.fn.step.results` | Withdrawn; [fn.erase.call](#marking-a-function-erased) states it for erased functions |
| `logic.fn.step.calls` | Withdrawn. A pure logic fn calls no erased function |
| `core.syntax.steps`, `core.check.step` | Withdrawn, with the core statement `step`. The deed rules, the functions a permission record declares ([fn.erase.generated](#marking-a-function-erased)) and every former permission step are erased functions, called by the core's one call form |
| `core.syntax.functions` | The signature gains the flag of [core.check.erase](#the-core) |
| `core.check.call` | Permissions in the `needs` arguments are checked by its own text, which takes over what it cited from `core.check.step`. A permission passed by `&mut` comes back at the type the signature names for it, or at its own type where the signature names none (issue E6) |
| `core.check.enter.pinned` | "It is never an argument of a `jump`, `continue`, `break`, `return` or `step`" becomes "of a `jump`, `continue`, `break` or `return`, or of a call of an erased function, in any mode" |
| `perm.rules` and the deed rules of chapter 8 | Declared `#[attr(Erase)] pub trusted fn`; their signatures are unchanged except that each permission moves to `needs` or `gives` |
| `perm.fungible`, `perm.fungible.same.kind` (RFC 0003) | `Fungible::same` is an erased member, so its arguments may be permissions, including roots by `&`. A call of it is never a term, for any receiver; the pure case is not distinguished |
| `mem.trusted` and the permission steps of chapter 9 (`abandon`, `vacate`, `as_cells`, `as_bytes` and those built over Split and Join) | Erased functions, trusted or defined. A step that takes a runtime `Ptr` takes its logical address `p.addr` instead (issue E4) |
| `mem.containers.release` | A bump arena's `free` is an erased implementation only if `Allocator::free` is an erased member; otherwise releasing runs a call (issue E4) |
| `logic.unfold.checked` (RFC 0008) | "permission steps" reads "erased functions": neither is ever unfolded |

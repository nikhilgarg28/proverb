# 23. Proposed: language items of `std` (RFC 0018)

**Every rule in this chapter is proposed by
[RFC 0018](../design/rfcs/0018-lang-items.md). None is accepted and none is
implemented.** If the RFC is accepted, these rules move to chapter 16, and
the revisions at the end of this chapter apply. The attribute `#[attr(..)]`
is one row of the closed table of attributes, `syntax.attr`
([RFC 0028](../design/rfcs/0028-surface-grammar.md), accepted); this
chapter says what it holds and means.

## The data attribute

r[mod.attr.value]
`#[attr(v)]` may be written on every declaration and member, and on a
field, a variant and a parameter. `v` is a struct literal whose field
values are literals, so the compiler reads it without evaluating code. The
one value with a meaning is a `Lang` value (`mod.std.lang`). Any other
value is an error, until an accepted RFC gives one a meaning.

```
#[attr(Lang { item: "assert" })]              // in std: the language item `assert`
pub fn assert(c: bool) needs(&Abort) gives(@c) { .. }

#[attr(Tag { n: 1 })]                         // reject: mod.attr.value
fn f() {}
```

## Language items

`std::lang` declares, by the specification:

```
#[derive(Copy)]
pub struct Lang { pub(pkg) item: str }
```

r[mod.std.lang]
A rule that names a declaration of `std` names it by a language item: the
declaration carries `#[attr(Lang { item: "<name>" })]`, with `<name>` in
the table of
[RFC 0018](../design/rfcs/0018-lang-items.md#the-table-of-language-items).
A declaration has the meaning a rule gives it only through that value. Its
name, its module path and the names of its members give it none. A
declaration without one is ordinary, even when its name or path is that of
a language item. Outside `std`, `Lang`'s field is not visible
([mod.vis.fields](16-modules.md)), so no other package marks a declaration.

```
struct Alive { n: u32 }                      // an ordinary struct
fn begin_shared(a: &Alive) -> u32 { a.n }    // accept: an ordinary function
```

r[mod.std.lang.check]
Each name in the table is the `item` of exactly one declaration of `std`,
of the kind the table gives. Its signature, contract, class bounds and
trust are those the specification states for it. A missing, repeated,
unknown or mismatched language item is an error in `std` at the
declaration, and no program is checked against a `std` that has one.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `mod.std.builtin` | Adds `Lang`, in `std::lang` |
| `mod.std.trusted` | A trusted declaration of `std` is a language item, and its `item` says which trusted rule of the trust model it is. A trusted declaration without one is an error |
| `core.check.intrinsic` | The explicit declaration metadata it requires is the language item. A function of `std` whose body is a primitive of the core has the body `..` and the language item `intrinsic.<op>.<mode>.<type>`; `..` alone still means a body to come |

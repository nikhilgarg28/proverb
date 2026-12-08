# 23. Proposed: language items of `std`, and a closed set of attributes (RFC 0018)

**Every rule in this chapter is proposed by
[RFC 0018](../design/rfcs/0018-lang-items.md). None is accepted and none is
implemented.** If the RFC is accepted, these rules move to chapter 16, and
the revisions at the end of this chapter apply. The chapter depends on the
data attribute `attr` and the class `Literal` of the macros RFC (draft).

## Attributes

r[mod.attr.closed]
An attribute's name is one of those in the table of attributes in
[RFC 0018](../design/rfcs/0018-lang-items.md#a-closed-set-of-attributes):
`derive`, `model`, `decreases`, `path`, `cfg`, `cfg_attr`, `test`,
`ignore`, `attr` and `wrap`. Its arguments and the declarations it is
written on are those its row gives. Any other name is an error. A macro is
used as an attribute only inside `derive` or `wrap`, and typed data is
attached only by `attr`.

```
#[derive(Copy)]
struct Point { x: u32, y: u32 }              // accept
#[inline]
fn f() {}                                    // reject: mod.attr.closed
```

## Language items

`std::lang` declares, by the specification:

```
#[derive(Literal, Copy)]
pub struct Lang { pub(pkg) item: str }
```

r[mod.std.lang]
A rule that names a declaration of `std` names it by a language item: the
declaration carries `#[attr(Lang { item: "<name>" })]`, written as a struct
literal, with `<name>` in the table of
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
| `macro.attr` (proposed by the macros RFC) | `attr` may be written on every declaration and member, not only fields, variants, parameters, statics and functions. A `Lang` value is read by the compiler (`mod.std.lang`); every other value still has no effect but what macros read |
| `macro.use.attribute` (proposed by the macros RFC) | An attribute macro is used as `#[wrap(m(args))]`, not `#[m(args)]` |
| `mod.std.trusted` | A trusted declaration of `std` is a language item, and its `item` says which trusted rule of the trust model it is. A trusted declaration without one is an error |
| `core.check.intrinsic` | The explicit declaration metadata it requires is the language item |

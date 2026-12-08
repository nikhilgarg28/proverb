# 23. Proposed: built-in attributes and language items (RFC 0018)

**Every rule in this chapter is proposed by
[RFC 0018](../design/rfcs/0018-lang-items.md). None is accepted and none is
implemented.** If the RFC is accepted, these rules move to chapter 16, and
the revisions at the end of this chapter apply.

## Attributes

r[mod.attr.closed]
An attribute's name is one of those in the table of attributes in
[RFC 0018](../design/rfcs/0018-lang-items.md#a-closed-set-of-attributes):
`derive`, `model`, `decreases`, `path`, `cfg`, `cfg_attr`, `test`,
`ignore`, `wrap` and `lang`. Its arguments, the declarations it is written
on and the packages that may write it are those its row gives. Any other
name is an error. A macro is used as an attribute only inside `derive` or
`wrap`.

```
#[derive(Copy)]
struct Point { x: u32, y: u32 }              // accept
#[inline]
fn f() {}                                    // reject: mod.attr.closed
```

r[mod.attr.std]
An attribute that the table reserves to `std` is an error in any other
package.

## Language items

r[mod.std.lang]
A rule that names a declaration of `std` names it by a language item: the
declaration carries `#[lang = "<name>"]`, and `<name>` is in the table of
[RFC 0018](../design/rfcs/0018-lang-items.md#the-table). A declaration has
the meaning a rule gives it only through that attribute. Its name, its
module path and the names of its members give it none. An unmarked
declaration is ordinary, even when its name or path is that of a language
item.

```
mod mine {
    pub fn assert(n: u32) -> u32 { n }       // an ordinary function
}
fn main() -> u32 { mine::assert(3u32) }      // accept: runs to 3
```

r[mod.std.lang.check]
Each name in the table is declared exactly once in `std`, by a declaration
of the kind the table gives. Its signature, contract, class bounds and
trust are those the specification states for it. A missing, repeated,
unknown or mismatched language item is an error in `std` at the
declaration, and no program is checked against a `std` that has one.

r[mod.std.lang.outside]
`#[lang]` is written only in `std`.

```
#[lang = "deed"]
struct Mine {}                               // reject: mod.std.lang.outside
```

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `mod.std.trusted` | A trusted declaration of `std` is a language item, and its name says which trusted rule of the trust model it is. A trusted declaration without one is an error |
| `core.check.intrinsic` | The explicit declaration metadata it requires is the language item |

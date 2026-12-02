# 19. Rust's spellings (RFC 0004)

**Every rule in this chapter is accepted by
[RFC 0004](../design/rfcs/0004-rust-spellings.md) and none is implemented
yet.** The examples in this chapter do not parse today, and the rest of
the specification still uses the old spellings. When the rewrite and the
implementation land, together, each rule here replaces the rule named
beside it, the rule ids listed at the end are renamed, and the keywords
change throughout the specification, the library and the examples.

## Traits

r[gen.trait]
A trait is declared with the keyword `trait`: `trait Ord: Eq { .. }`. The
word `interface` does not declare one. This is what `gen.interface` calls
an interface, and nothing else about it changes.

## Uses

r[mod.use]
`use a::b::c;` imports the visible module or declaration named by the
path, in each form that `mod.import.forms` gives, with `use` where that
rule has `import`. The word `import` does not begin one.

```
use std::net::http;                       // http::Client
use std::net::http as h;                  // h::Client
use std::net::http::{Client, Request};    // Client, Request
```

r[mod.use.c]
`use "header.h" { .. }` imports C declarations
([trust.import](11-trust-and-c.md)). The string form is not a module path.

r[mod.use.reserved]
`import` and `export` are reserved words. Neither is a name, and neither
begins a declaration.

## Classes

r[types.class.derive]
A class is declared in a `#[derive(..)]` attribute on the type, alone or
beside derived traits. `!Discard` is written there, and nowhere else.
Nothing stands between a type's parameters and its body.

```
#[derive(Copy)]
struct Ref<k: Lifetime, T> { .. }

#[derive(Logical)]
struct GraphId { .. }

#[derive(!Discard)]
struct Lent<k: Lifetime, B> { .. }

#[derive(Copy, Model, Clone)]
struct Point { x: i32, y: i32 }
```

r[types.class.derive.compiler]
`Copy`, `Logical` and `!Discard` are derived by the compiler, which checks
what each class requires of the type's fields (`types.class.copy`,
`types.class.logical`, `types.class.discard`). No implementation of a
class is written, and no `derive impl` gives one.

## Rule ids this chapter would rename

These renames take effect with the rewrite.

| Now | Renamed |
|---|---|
| `gen.interface` and the ten rules under it | `gen.trait`, `gen.trait.assoc-bound`, `gen.trait.contract`, `gen.trait.default`, `gen.trait.default.contract`, `gen.trait.default.override`, `gen.trait.laws`, `gen.trait.logical`, `gen.trait.members`, `gen.trait.perm`, `gen.trait.super` |
| `core.check.interface` | `core.check.trait` |
| `fn.closure.move.interface` | `fn.closure.move.trait` |
| `mem.alloc.interface` | `mem.alloc.trait` |
| `mod.vis.interface` | `mod.vis.trait` |
| `overview.rule.interfaces` | `overview.rule.traits` |
| `text.fmt.interfaces` | `text.fmt.traits` |
| `text.lit.interface` | `text.lit.trait` |
| `values.drop.interface` | `values.drop.trait` |
| `mod.import`, `mod.import.forms`, `mod.import.namespaces`, `mod.import.file`, `mod.import.clash`, `mod.import.c` | `mod.use`, `mod.use.forms`, `mod.use.namespaces`, `mod.use.file`, `mod.use.clash`, `mod.use.c` |
| `types.class.syntax` | `types.class.derive` |

The eleven `trust.import` rules keep their ids: they are about importing
C declarations, whatever word begins the block.

# What does a closure list, and how?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md), accepted 2026-12-25
- **Blocks:** closures that read through a `Ref`, assert, or rely on a fact, passed to `all`, `any`, `filter` and other functions
- **Rules:** `syntax.capture.entry`, `fn.capture.entry`, `fn.capture.all`, `fn.capture.by-type`, `fn.capture.about`, `fn.capture.fact`

## Question

Does a closure list everything it uses from around it, with a type for what
has no name, as
[RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md) proposes?

## Options

The owner has agreed to the form of an entry: a mode, and a local or a
fungible type, as in `[x, &y, &mut n, &Alive<k>, @(i < xs.len())]`. Two parts
were left. The RFC recommended the first option of each:

1. **Facts.** Listed like everything else, or known in the body without an
   entry, because a proof can be copied and using it limits nothing.
2. **When `&T` is borrowed.** At each call of the closure, by whoever calls
   it, or from where the closure is written, as `&x` is. With the second, a
   closure that lists `&Alive<k>` or `&Abort` can't be stored, so `map` and
   `filter` could no longer take one.

## Log

### 2026-12-24, raised

`r.iter().all(|x| x.get() < 128)` was refused in work on the speed of `std`.
Asked whether closure types should carry permissions, the owner asked why the
closure doesn't capture the permission in shared mode instead. The first
proposal borrowed it without listing it.

### 2026-12-25, a closure lists what it needs

The owner wants the closure to list everything it needs, and naming a value by
its type to work for every fungible type, not only permissions. `_` as an
expression stays for proof search only. `_: T`, `x: T` and `bind!` were
considered, and the owner chose the bare type.

### 2026-12-25, RFC 0123 accepted

The owner accepted it on a decision card at 06:41Z, with the first option of
each part.

### 2026-12-25, a listed borrow is held

Asked what differs between listing a permission by name and by type, the owner
chose at 06:53Z that both are held while the closure lives, the second option
of part 2. The RFC and its rules now say so. `map` and `filter` take such a
closure once closures that hold borrows can be stored.

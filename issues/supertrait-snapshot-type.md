# `Snap` of a supertrait's associated type in a trait's logic

- **Kind:** task
- **Status:** later
- **Rules:** `gen.trait.super`, `core.check.trait`

## Goal

A trait's logic fn can name `ModelOf<<Self as Base>::Key>` for a supertrait
`Base`, and a run-time `Key` itself. It cannot name
`Snap<<Self as Base>::Key>`:

```
trait Base { type Key; }
trait Sub: Base { logic fn owns(k: Snap<<Self as Base>::Key>) -> Prop; }
```

The compiler reports P0300 at `Sub`. The same holds one trait further down,
for a trait whose supertrait's own logic names `Snap` of its associated type.

## Why it is refused

A trait's interface takes the types that its members name, and each bound
fixes them. For the model, a bound fixes the type `<T as Base>::Key`, and
substituting `T` is enough. Core has no type for another type's snapshot
type, so a bound fixes it by a logical variable, `T::Base::Key`. When a third
trait's bound brings `Sub`, the kernel renames the variables of `Self` itself
(`Kernel.paramRenaming`) and not those of its associated types.

## Required behavior

Both kernels rename the variables of the associated types of `Self`'s
supertraits where they rename `Self`'s, or Core gets a logical type for the
snapshot of a type. Then the compiler accepts the program above, also through
a trait below `Sub`.

## Log

### 2026-12-24, thread "Fix Core's model blow-up on nested types"
Found while building supertrait types for a `Vec` over any Corp, whose logic
names only models.

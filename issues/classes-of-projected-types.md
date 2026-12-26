# Classes of an associated type that an implementation gives, inside a struct

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `types.class.copy.param`, `types.class.discard.param`

## Task

A struct whose field is an associated type of its parameter is refused with
P0907 where an implementation, not a bound, says what that type is:

```proverb-loose
trait Source { type Item; }
struct Numbers {}
impl Source for Numbers { type Item = u32; }
#[derive(Copy)]
struct Holder<S: Source> { item: S::Item }
fn twice(h: Holder<Numbers>) -> (Holder<Numbers>, Holder<Numbers>) { (h, h) }
fn lost(h: Holder<Numbers>) { }
```

The core finds the implementation by its evidence, so it knows that
`Holder<Numbers>` is `Copy`. Elaboration's `Env::classes` replaces the type
parameters of a field without its evidence, and has no table of what each
implementation gives. The type checker's `Copies::projection` answers "not
known" for the same reason, which is taken as `Copy`.

Without `derive(Copy)` the program that drops the value is refused in the
same way.

**Done when** both functions check, and the same `twice` with
`type Item = Big`, a type that is not `Copy`, is refused with P0310.

## Log

### 2026-12-26

Found while building RFC 0162. It was so before.

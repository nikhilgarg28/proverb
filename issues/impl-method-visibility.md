# A method of an implementation for a private type is refused as too visible

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `mod.vis.signature`

## Task

A method that implements a `pub` trait is checked as if every crate could call
it, also where the implementation names a private type and so cannot be used
outside that type's module.

```proverb-loose
pub trait Read<T> { fn read(&self, from: &T) -> u32; }
struct Secret {}
pub struct Reader {}
impl Read<Secret> for Reader { fn read(&self, from: &Secret) -> u32 { 1u32 } }
```

gives P0105: "`read` is visible in every crate, and its declaration mentions
`Secret`, which is visible only in its module and descendants".

The same happens to a closure, where the program has no declaration to change:

```proverb-loose
struct Secret {}
fn with(f: |&Secret| -> u32, s: &Secret) -> u32 { f(&s) }
fn main() -> i32 { let s = Secret {}; let _a = with([] |s| 3u32, &s); 0i32 }
```

The message names `invoke`, a method of the trait in `std` that the closure is
made to implement.

`mod.vis.signature` checks each method "at its effective visibility, including
its container". An implementation is a container whose audience is no wider than
that of the types in its header.

**Done when** both programs check, a `pub` method of an implementation whose
header has only public types is still refused for a private type in its
signature, and the reference model in Lean agrees.

## Log

### 2026-12-23

Found while testing closures with a wrong number of parameters.

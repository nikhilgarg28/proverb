# A tuple as the argument for `T: Fungible` is refused

- **Kind:** design
- **Status:** open
- **Blocks:** nothing
- **Rules:** `perm.tuple`, `core.check.evidence`

```proverb-loose
use std::perm::{Abort, Fungible, Heap};

fn need<T: Fungible>(x: u32) -> u32 needs(&T) { x }
fn f(t: (Abort, Heap)) -> u32 { need<(Abort, Heap)>(1) # (&t) }
```

`perm.tuple` says that a tuple of `Fungible` types is `Fungible`, and the type
checker agrees. The call is then P0907: the evidence that elaboration writes
for the bound does not prove it. The same holds for `((), ())`, but not for `()`.

The evidence is the built-in implementation for tuples (`gen.scope.tuple`),
which the core has for `Scope` alone. Two ways out:

1. The core gets a built-in implementation of `Fungible` for tuples beside the
   one for `Scope`, in the Lean model first. Its member `same` is proved from
   the parts'.
2. `std` writes the implementation for each length in ordinary code, and
   elaboration cites that. Nothing is added to what is trusted.

## Log

### 2026-12-25

Found while building the function pointers of RFC 0135.

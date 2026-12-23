# RFC 0083: The module and prelude entry for Phantom

- **Status:** draft
- **Issue:** issues/phantom-module.md
- **Supersedes:** none

## Summary

Declare the marker trait `Phantom` in `std::marker` by rule and make it
available through the prelude. This records the name lookup implemented
in M1 step 8. It resolves only the `Phantom` placement in D128.

## Motivation

RFC 0080 defines which types are `Phantom`. A caller also needs to know
where to import that trait and whether the short name denotes it.

```proverb
use std::marker::Phantom as Ghost;

fn by_name<T: Phantom>(x: T) -> T { x }
fn by_path<T: Ghost>(x: T) -> T { by_name<T>(x) }
fn main() { by_path<()>(()); }
```

## Design

The compiler declares one trait in `std::marker` alongside `Copy` and
`Discard`. The prelude brings that declaration into scope. A renamed
import and the prelude name supply the same bound. Ordinary shadowing
rules apply. Importing `Phantom` from `std::mem` fails because lookup
there uses the declarations of that module.

## Rules

| Rule | Examples |
|---|---|
| `mod.prelude` | `litmus-packages/phantom-module/marker.accept.json`, `litmus-packages/phantom-module/marker.reject.json` |
| `mod.std.builtin` | `litmus-packages/phantom-module/marker.accept.json`, `litmus-packages/phantom-module/marker.reject.json` |

## Interactions

The two entries in chapter 16 affect resolution only. Derivation and
erasure still follow `types.class.phantom` and `erase.phantom`. No new
permission, proof, runtime operation, foreign interface or trusted
primitive is introduced. Name resolution reports P0100 for a missing
import. The Lean reference and compiler must agree on the marker identity.

## Alternatives

Requiring an explicit import would break unqualified bounds. Putting the
trait in `std::perm` would separate it from the other compiler-defined
marker traits even though ordinary structs can derive it.

## Prior art

[RFC 0059](0059-any-module.md) records the module and prelude entry for
`Closed`, another compiler-defined marker trait.

## Unresolved questions

[The owner decision](../../issues/phantom-module.md) concerns only the
two module entries. The M1 driver checked the two example sources as
loose packages. It accepted the renamed marker and rejected the import
from `std::mem` with P0100.

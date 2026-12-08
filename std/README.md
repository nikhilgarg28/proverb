# The standard library

The crate `std` (`mod.std`), in Proverb. Its design is
[design/standard-library.md](../design/standard-library.md); which of its
names need no import is the table of `mod.prelude`.

## What is here

| Module | Holds |
|---|---|
| `option`, `result` | `Option` and `Result`, with Rust's API adapted to proofs: extraction is proved, and there is no `Option<&T>` |
| `class` | `Drop`. `Copy`, `Discard` and `Logical` are declared by `mod.std.builtin` |
| `cmp`, `clone` | The comparison traits and `Ordering`, and `Clone` (`gen.std`) |
| `logical` | `Model`, and the logic functions on `Nat` that the integer methods are stated with. `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `model`, `snap` and `final` are declared by `mod.std.builtin` |
| `lifetime` | Opaque `Lifetime`, shared `Ref`, borrowed `Alive`, copy reads and shared accessors |
| `ops` | `assert` |
| `test` | Consuming test reports, unit and Result conversions, and the Boolean `expect` helper |
| `prim` | The methods of the integer types, one file per type |
| `perm` | Checked `Resource` laws, opaque locations, and primitive tokens |
| `iter` | `Iterator::next` and the owning conversion `Consume::into_iter`, publicly re-exported as `std::IntoIterator` |
| `mem` | `replace` and `swap`, as ordinary functions. The memory permissions and primitives are still to be written |
| `alloc`, `vec`, `boxed`, `text`, `hash`, `fmt` | Nothing yet: a file that says what the module will declare |

`Ptr`, `size_of` and `align_of` in `mem` are declared by
`mod.std.builtin`. What the other modules will declare waits on the
questions in [issues/std-library-gaps.md](../issues/std-library-gaps.md);
until it is written, the compiler finds those names in their modules with
no declaration (`PLANNED` in `compiler/crates/resolve/src/names.rs`,
[issues/compiler-reads-std.md](../issues/compiler-reads-std.md)), so that
programs import them from where they will be.

## How it is written

- **Declarations first.** Each function is declared with the contract the
  specification gives it. Its body is `{ .. }` until the logic and a
  backend can check and build it (`mod.std.pending`). Where the
  specification states no contract yet, the declaration has none, and the
  gap is listed in the issue above: a missing contract promises less, and
  is never trusted.
- **Generated files.** `cargo xtask std` generates the `prim.prvb` module and
  the per-integer files used by loose-source tools from `prim/int.template`.
  Edit the template; `cargo xtask check` checks the generated files.
- **Built in.** Manifest builds load the embedded crate from `lib.prvb` and
  follow its module declarations. The primitive inherent implementations
  share the `std::prim` module. `proverb typecheck --std std` checks
  the on-disk library through the loose-source compatibility path.
- **Checked.** `cargo test -p proverb-types` parses, resolves and type
  checks the package, and fails on any error; `cargo test -p
  proverb-resolve` fails if a name of the prelude is missing.

Referenced std free functions and shared reference methods with implemented
source bodies enter the same elaboration and Core checks as user functions.
A declaration with a pending body cannot supply code.

```proverb
fn read_held(n: &u32) -> u32 {
    using r = n.lend();
    let value = r.get();
    prove(value === n);
    value
}
```

Shared lending captures the held value's model. The checked read and
accessor contracts relate the result to that model. The captured model
is erased together with the key and capability.

A helper that reads a reference writes `needs(&Alive(k))`. A lending scope
can supply that borrowed capability and consumes it during cleanup. The
reference can move through generic helpers and aggregates within the
scope. `r.deref()` yields a read-only place, including for a non-Copy
referent or a slice. An alias such as `let view = &r.deref();` borrows the
capability for as long as the alias is in scope. Both build profiles erase
the capability and key. Use
`proverb build --trust-report assumptions.json` to inspect the trusted
declarations used by the build. The [lifetime task](../issues/std-lifetime-build.md)
tracks the rest of the library.

`using mut r = place.lend_mut()` holds a mutable place exclusively.
`r.deref_mut()` yields a mutable place, and `r.freeze()` consumes the
exclusive reference and returns a shared one of the same lifetime.
The updated referent stays in the owner's storage. The checker forgets
stale facts about its original value. Scoped cleanup consumes `Alive(k)`
and establishes `Dead(k)` for the same key while the place is still held.
Pure logical functions can carry a proof of `Dead(k)` they receive. Owned
lending, reclaiming and returning a first-class death proof remain tracked
in the lifetime task.

The private lifetime carrier implements the checked `Resource` laws. A
live contribution is exclusive, and ended contributions can coexist. The
library creates a live token with `Token::create` and uses `Token::update`
with a proof that changing live to ended preserves validity in every frame.
The transition keeps the exact location. The public `Lifetime`, `Alive`
and `Dead` interfaces still need to connect to this carrier.

`std::perm::Resource` lets a source implementation prove the laws of its
logical type, including `valid_empty`. Generic pure logical functions can
call those laws through a `Resource` bound. `Loc<R>` retains its carrier
type in logical signatures. An erased `logic fn` can take
`Token<R>(loc, value)` by value or shared borrow, take it through `needs`,
and return owned tokens and checked logical results. A named result tuple
can give the location for a returned token and a proof about an earlier
logical result. Calls between these helpers carry the selected `Resource`
witness. Pass token requirements explicitly using `# (..)`.

A resource helper can call `Token::create(value, valid)` to obtain a fresh
location and its owned token. The validity proof uses the checked
`Resource` implementation for the value's type. `Token::split(a, b, token)` consumes a combined token and returns its two
contributions. `Token::join(first, second)` combines owned tokens from one
location. `Token::update(token, value, frame)` consumes a token and
returns the new contribution when the frame proof checks.
`Token::validate(&token)` gives a validity proof for the contribution.
`Token::validate_two(&first, &second, distinct)` gives a validity proof
for the join of distinct borrowed contributions at one location. A free
runtime function can call these operations and resource helpers in
statements and bindings, including in branches and loops. The lifetime
task tracks runtime snapshots and general permission wrappers. A
source resource step with only borrowed `Alive` requirements
erases at its call site. Its caller fixes each lifetime key
before looking for a permission of the exact type.

## Type/numeric reconciliation status

The integer template now states the finite-width contracts for signed and
unsigned shifts, counts, rotations, byte permutations and LE/BE/NE byte
conversion. Signed wrapping explicitly normalizes a Euclidean remainder;
it does not reuse truncating `%` on negative intermediates. Saturating
shifts are absent. `logical::count_finite` has an ordinary terminating
recursive definition used by the public population-count contracts; it is
not a trusted declaration. The Lean integer model independently executes
the accepted edge/width matrix. Source logical definitions and runtime
`{ .. }` bodies still await full core/proof checking.

On-disk generated size files use 64 bits and byte contracts use little
endian. Package loading specializes the exact shipped generated sources
from the same template for the selected width and endianness, preserving
file and declaration identity. A supplied library whose generated sources
have been edited retains its own declarations; no textual rewriting is
applied to arbitrary replacement code.

Option and Result now contain ordinary conditional comparison bodies, with
None before Some and Ok before Err independently of enum declaration order.
Frontend checks are not verification of these generic implementations.
Checked unbounded-arity tuple implementation generation and all generic
conversion pairs still require the generic-core/RFC 0003 streams. These
gaps remain open in the reconciliation task and std-library issue.

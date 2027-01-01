# Which Rust interface should Proverb print?

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0248 and building Rust source output
- **Rules:** `rustout.forget`, `rustout.modules`

## Question

[RFC 0248](../design/rfcs/0248-readable-rust.md) · [Proposed chapter](../spec/248-proposed-rust-output.md)

### 1. Which `!Discard` results may Rust forget?

```rust
let builder = block_builder_new(16);
std::mem::forget(builder);
```

**Recommend the same check for both languages.** A C entry returning a
boxed builder and a Rust entry returning it by value can both qualify.
Dropping the concrete result must be safe and forgetting it may only
leak its own storage. Check fields, allocation, effects and duties as
in `rustout.forget`. Mark the result `#[must_use]`. If the check fails,
keep a valid C entry C-only and reject a requested Rust entry.

Hiding every such result loses the builder constructor. Admitting every
result would let a caller forget even a fieldless ticket that must clear
a registration. A warning cannot discharge a duty. This decision gives
no linear type the `Type` bound of RFC 0234.

### 2. Should separately generated libraries share a dependency?

```rust
let token: reader::Token = parser::parse(42);
```

**Recommend independent copies for independent invocations.** Generate
both libraries together when values cross. Their thin crates can be
published separately if consumers resolve the same implementation.
They share its dependencies and minimum Rust library.

Extracting a smaller common crate could save that cost. Every crossing
would need an approved external interface. A single call that needs a
proof requires both packages in one implementation. Check type and
static identity, features, impls, allocators and symbols in the final
graph. Identical version strings cannot ensure this.

## Decisions

Nikhil chose explicit external entries and shared parts of `&Rust`.
An ordinary `pub fn` stays inside. A C entry can also have a safe Rust
function. A [separate module](../design/decisions/rust-c-entries-use-c-api.md)
exports C symbols only when `c-api` is enabled. The feature defaults to off.
The [earlier rights test](../design/decisions/rust-exports-take-foreign-roots.md)
is superseded. Libraries generated together share one implementation.
Only crates calling Rust or caller code guard against unwinding.
Cargo tests use a hook. The printer refuses unknown operations.
Compare with C and check shared programs byte for byte. The
[register](../design/decisions/README.md) records these decisions.

## Evidence

[External entries, shared types and hook counterexamples](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/DIRECTION.md) ·
[Self-printing and compiler gaps](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/SELF.md) ·
[Abort and assertion trials](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/FAILURE.md) ·
[Mixed Cargo builds](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/FOLLOWUP.md) ·
[Library requirements](https://github.com/nikhilgarg28/proverb/blob/118d534672ee58a4cb64ddf92572f84d82c6efac/spikes/rust-output/RUST.md)


## Log

### 2027-01-01, project thread on Rust output

Nikhil answered “Yes to all of it” at 20:18:01Z to the four recommendations
on rights, modules, panic scope and comparison with C. The [RFC](../design/rfcs/0248-readable-rust.md)
links the four decision records. They did not decide the `!Discard` boundary
or accept this RFC.


### 2027-01-01 20:45Z, same thread

Nikhil asked about external functions, the Rust permission bundle,
deduplication, stronger tests and programs that print as themselves.
The draft follows that direction. They have not approved a new export
syntax, separate-crate extraction or changing the by-value decision.

### 2027-01-01 21:22–21:25Z, same thread

Nikhil approved external Rust functions, shared rights from `&Rust`, one
implementation per invocation with thin libraries, the test hook and
self-printing programs. Owned roots stay C-only. They prioritized a
working printer before incremental caching. They asked for an explicit
language if the two interfaces differ, and for case-insensitive names.
The two interfaces differ. The formatter spelling and optional `c-api`
adapters are proposals from the coordinator. The RFC is still a draft.

### 2027-01-01 21:42:07Z, same thread

Nikhil answered “This is great” to the safe Rust function and the
separate C entry behind `c-api`, off by default. They endorsed this
as a later build step. The two questions above still await a decision.

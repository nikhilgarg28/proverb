# Which Rust interface should Proverb print?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil in the Rust output project thread on 2027-01-01, 22:28–22:44Z
- **Blocks:** none
- **Rules:** `rustout.safe`, `rustout.forget`, `rustout.modules`, `rustout.cross`

## Question

No choices remain open. [RFC 0248](../design/rfcs/0248-readable-rust.md)
and its [chapter](../spec/248-proposed-rust-output.md) remain proposed.

## Decisions

- [Safe Rust must preserve proved facts](../design/decisions/safe-rust-preserves-proofs.md).
  Only `pub extern` requests a supported interface. Rust lends shared
  parts of `&Rust`. [C symbols](../design/decisions/rust-c-entries-use-c-api.md)
  need an explicit feature.
- [No `!Discard` value](../design/decisions/rust-results-must-be-discardable.md)
  may reach safe Rust, even if forgetting it would only waste storage.
- [One Rust crate per Proverb crate](../design/decisions/rust-keeps-crate-boundaries.md).
  Share a library through Cargo. A package's binary and integration test
  are clients of its normal library.
- [Proof-taking calls between crates](../design/decisions/rust-proof-calls-between-crates.md)
  use `#[doc(hidden)] pub unsafe fn` with the proved fact at each call.
  The coordinator proposes hidden safe functions for unrestricted calls.
- Only crates calling Rust or caller code check the panic strategy.
  Cargo tests use a hook. The RFC proposes a non-unwinding call boundary
  even where the hook can be bypassed. Compare output with C and check
  common programs byte for byte.

## Evidence

[Outside Rust clients, feature changes and panic boundaries](https://github.com/nikhilgarg28/proverb/tree/4b0d81c71ad896411ed6a6cd2d823beebdff6193/spikes/rust-output/cross) ·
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

### 2027-01-01 22:28–22:44Z, same thread

Nikhil preferred the opposite of both recommendations at 22:28:45Z.
They excluded all `!Discard` results and chose a separate crate for a
shared library. At 22:42:50Z they clarified the package and crate
distinction. At 22:44:00Z they agreed to hidden unsafe proof calls.
At 22:44:39Z they gave the governing rule, “So the rule is that generated
code can't break unless the user falls to unsafe rust”. These answers
close the questions without accepting the RFC.

### 2027-01-01, queued checks of the migration

On the compiler at the base of PR 1337, a record with a counter and a
`Vec<u8, Malloc>` failed P0216 at the vector field. Adding
`#[derive(!Discard)]` gave P0311 at the opening brace of the function
leaving the box unused. With `#[derive(Drop)]` the same program built.
The derived type still failed P0225 at a call requiring `Discard`.

The LevelDB spike needed the same 15 removals of obsolete positive
`Discard` derives as the first printing trial. Its baseline then
checked. Deleting just the two negative derives added P0216 at
`BlockBuilder.buffer` and `FilterBlockBuilder.keys`.

With the negative derives removed, these two written destructors
passed in the migration. Each C release function took its box by
value and let it drop, without taking the record apart a second time.

```proverb
impl Drop for BlockBuilder {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}
}

impl Drop for FilterBlockBuilder {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {
        cxx_string_free(self.filters);
    }
}
```

The migration checked and built as a C object. The unboxed records
passed a `Discard` bound. With `NeedsMut = Malloc` the records still
dropped in scope but failed that bound. Both boxes failed it either
way. These checks establish source behavior. They do not establish
that a safe caller can forget a resource whose release matters.

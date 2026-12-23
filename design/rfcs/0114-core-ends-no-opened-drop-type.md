# RFC 0114: Core does not end a value whose `drop` was skipped

- **Status:** draft
- **Issue:** issues/core-and-partly-moved-drop-types.md
- **Supersedes:** none

## Summary

Core's rules for ending a local now say that a value whose type implements
`Drop` cannot end with a field moved out of it. This changes the text of
`core.check.end` and `core.check.return` and nothing else. No source program
changes meaning: the source rule, `values.open.owned`, already says this.

The owner decided it on 2026-12-01 (C8, in
[core-open-struct-with-plain-fields](../../issues/core-open-struct-with-plain-fields.md)):
once an open struct's fields are taken care of, "the enclosing type's `Drop`
requirements still apply". The Lean model and the compiler have checked it
since PR #466. Accepting this RFC makes the chapter say what they do.

## Motivation

```proverb-loose
struct Name { len: u32 }
struct File { name: Name, fd: u32 }
impl Drop for File { fn drop(&mut self) { } }   // closes `fd`

fn name(f: File) -> Name { f.name }             // P0304: `f` is not closed
```

Elaboration refuses this program. Before PR #454 it did not: it moved `name`
out, ended the other field and ended `f`, and the file was never closed. Core
accepted that, because `core.check.end` allows an open place whose remaining
fields are plain or moved-out, and it does not mention `Drop`. With this rule
a mistake of that kind in elaboration is caught by the checker.

## Design

An open place whose type implements `Drop` does not end. It has to be made
whole again, and then dropped or moved out. This holds for a local and for any
open place inside it, and `return` asks the same of every local.

The one exception is the `self` of a `drop`. Its fields are what is left to
drop, and `core.check.drop-def` already says how it ends.

`core.check.return` said that a local must be "moved-out or plain". That was
stricter than `core.check.end`, and than the model and the checker, which use
one condition for both. It now refers to `core.check.end`.

Enums are not affected yet. The compiler refuses a `Drop` implementation for
an enum. When one is added, a `case` that takes a payload out needs the same
condition.

## Rules

| Rule | Examples |
|---|---|
| `core.check.end` | `litmus/values-open/drop-type-made-whole.accept.prvb`, `litmus/values-open/drop-type-taken-by-pattern.reject.prvb` |
| `core.check.return` | `litmus/values-open/drop-type-made-whole.accept.prvb`, `litmus/values-open/drop-type-field-moved.reject.prvb` |

Elaboration refuses the two rejected programs before Core sees them. The Core
programs that only this rule refuses are in `litmus-chapter13/`, with names
that start with `drops-a-type-with-a-drop-implementation` and
`drops-a-field-moved-out`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None in source programs. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | None. A source program gets P0304 from elaboration. |
| Trust model and Lean model | Elaboration is no longer trusted to run the `drop` of a value that lost a field. The model and the checker already have the condition. |

## Alternatives

Core could leave it to elaboration, since Core never drops on its own. Then
`values.open.owned` is checked in one place only, and the mistake above goes
unnoticed.

## Prior art

Rust refuses to move a field out of a type that implements `Drop`
([E0509](https://doc.rust-lang.org/error_codes/E0509.html)).

## Unresolved questions

None. There is nothing left to build.

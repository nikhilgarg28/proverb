# RFC 0254: What a core declaration may name

- **Status:** draft
- **Issue:** issues/core-declaration-names.md
- **Supersedes:** none

## Summary

Each type in a declaration of the core names only what the declaration
introduces before it. This covers functions, structs, enums, unions, statics,
traits and implementations. It changes the core of chapter 13 only. No source
program is known that it affects.

Pull request 1349 has the check for the Lean model and the compiler. It closes
a soundness hole, so it was written before this text.

## Motivation

This core program, in Rust-like notation, declares `Z` nowhere outside the
two bodies:

```rust
struct Pf<i: bool> { b: bool, pf: @(i == true) }
struct Hold { t: Pf<Z> }

fn close() -> Hold {
    let Z = true;
    Hold { t: Pf { b: true, pf: refl } }    // `t` has the type `Pf<true>`
}

fn main() -> (r: bool, pf: @(false == true)) {
    let Z = false;
    let h = close();
    (false, h.t.pf)                         // `t` has the type `Pf<false>`
}
```

Each body reads the field's type with its own `Z`, so the program proves
`false == true`. Both checkers accepted it. A signature, an enum's payload and
an implementation's associated type have the same problem.

A body could also take a name that already means something:

```rust
fn close<T: Flag>(x: Pf<true>) -> Pf<T::Flag> {
    let T::Flag = true;     // now `Pf<true>` passes as `Pf<T::Flag>`
    x
}
```

`T::Flag` stands for what `T`'s implementation of `Flag` gives to proofs. Called
with a type whose implementation gives `false`, `close` proves `false == true`.

## Design

A declaration introduces its names in order, and each type may name those
before it. `core.syntax.functions` gets a table with the parts of a signature,
and `core.syntax.decls` a paragraph on the other declarations.

These stay accepted:

- a result's type or a `gives` entry that names a parameter or `final x`;
- a later field's type that names an earlier field;
- an associated type that names the logical parameters it binds itself, and a
  bound on it that names them.

These are refused, at the declaration and whether or not anything uses it:

- any name that nothing declares, also of a type;
- a parameter's type that names a later parameter;
- `final x` of a parameter that isn't passed by `&mut`;
- a declaration that binds a name such as `T::Flag`;
- a body that gives a value the name of its type parameter `T`, or a name that
  belongs to it, such as `T::Flag`;
- an associated type whose own parameter has the name of one of the
  implementation's, as in `impl<k: Nat> Family for Own<k> { type A<k: Nat> = Tag<k>; }`.
  Two meanings of `k` would mix there, and that also proves `false == true`.

## Rules

| Rule | Examples |
|---|---|
| `core.syntax.functions` | `litmus/fn-result/index-own-names.accept.prvb`, `litmus/fn-result/index-own-names.reject.prvb` |
| `core.syntax.decls` | `litmus/core-static/handle-in-a-static.accept.prvb`, `litmus/core-static/handle-to-a-static-mut.reject.prvb` |

These examples already cite the rules, but none of them shows this change.
Source syntax can't express a program that breaks it, because the elaborator
resolves every name. The core programs that do are in `litmus-chapter13`, added
by pull request 1349: those whose names start with `signature-scope` and
`declaration-scope`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The core refuses a declaration with an undeclared name. |
| Contracts, logic and proofs | A name in a contract means the same in the body and at a call. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | Each declaration is checked once, by itself. |
| C interoperability | None. |

## Alternatives

Renaming the names a body binds, so that they never meet an undeclared one,
would stop the capture. The type would still have no meaning of its own.

Refusing such a name only where a value is used would repeat the check at every
use, and would accept a library whose declaration is wrong.

## Prior art

Rust refuses an undeclared name in any item, used or not.

## Unresolved questions

None.

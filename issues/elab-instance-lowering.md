# Lowering a generic function at one instantiation

- **Kind:** task
- **Status:** open

## Goal

Elaboration lowers a generic function once, with its type parameters left as parameters of the core (`GenericFnDecl`). Give it a second mode: lower a generic function's body at given type arguments, so that the core it makes is the body of one instance, with every type concrete.

## Why

Macros (RFC 0006, `issues/macros-build.md`) check a template once, where the macro is declared, as a function with one parameter per placement; a generic macro's is a generic function. Each use's code is then made from the core of that function and core-checked where it is placed. A generic macro's template is often not lowerable generically, and should not have to be: `macro fn matches<T>(e: Expr<T>, p: Pat<T>) -> Expr<bool> { `match $e { $p => true, _ => false }` }` matches on a `T` and discards it, which is right for each use's `T` (an enum) and not decidable for every `T`. Today such uses go to expansion.

## Required behavior

- `lower::function` at type arguments: the body's types are seen through the substitution, so `Types::kind` of a parameter is the kind of its argument, and `core_ty` gives concrete types.
- The type arguments come from a call in another function's body: they may be interned in that body's local interner, not the global one. The mode carries them into the callee's universe (or interns them globally) so that kinds and core types are right.
- Errors at an instantiation name the instantiation (this is elaboration's P0300 family).

## Gaps found

1. `match` on a value of a type parameter is P0300, even with only `_` or binding arms. Generically this is also a question of whether a `T` may be discarded; at an instantiation it is not.
2. There is no way to lower a body at type arguments; see Goal.

## Log

### 2026-12-04

Opened from the macro build, at the owner's request for the generic gaps it needs.

### 2026-12-04

Gap 2 is built for macros in #69: `Types::instance` makes elaboration see each type parameter as its argument, and a generic macro's definition check is lowered at each use's type arguments. It covers type arguments that are global types with no parameter in them; types interned in a caller's local interner are still reported. Gap 1 (a `match` on a value of a type parameter, lowered generically) is not needed by macros and is not done.

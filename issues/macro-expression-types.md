# The type of an expression argument

- **Kind:** decision
- **Status:** open
- **Blocks:** `requirement-message`, `Expr.ty`, `v.typed<T>()`
- **Rules:** `macro.value.code`, `macro.value.any`, `macro.require`

## Question

`macro.value.code` gives an `Expr` its type, `ty`, and `macro.value.any` lets
macro code convert an `Expr<Any>` back with `v.typed<T>()`. Both read the
type of an argument expression while the macro runs. Expansion comes before
type checking, so for an argument like `1u32 + x` the expander does not know
that type.

The owner prefers a `typeof`-like construct, at least for expressions: `a.ty`
is a type written `typeof(e)`, where `e` is the argument, and type checking
gives it its meaning where the code is placed. These questions are still open:

1. **Who writes it?** Only generated code (placing `$(a.ty)` gives
   `typeof(e)`), or users too, as surface syntax.
2. **Is the operand evaluated?** The proposal: no. `typeof(e)` types `e` and
   runs nothing.
3. **Scope.** `e` may name locals of the function that holds the use. The
   proposal: `typeof(e)` is allowed only where `e`'s names are in scope, so an
   item a macro generates outside that function cannot use `$(a.ty)`.
4. **Inference.** The proposal: the type comes from `e` alone, with literal
   defaults, never from how the surrounding code uses the result.
5. **`typed<T>()`** needs the type while the macro runs, not later. A
   `typeof` cannot give it. Options: expansion type-checks a use's arguments
   before it runs the macro, or `typed` is withdrawn. The RFC's `vec!`
   example already assumes the first: "the macro does not run until types
   are known". This build expands everything before type checking.

`t.require(X)` on `typeof(e)` then works like it does on any other type: the
generated check is placed where the use is.

## Log

### 2026-12-04, PR #69
Raised while building `macro.require`. `requirement-message` reads `a.ty` of
an `Expr` argument. The owner prefers a `typeof`-like construct for
expressions. Questions 1–5 are written for the owner.

### 2026-12-04, PR #69
The owner decided question 1: `typeof` is only for macros for now, written
by placing `$(a.ty)` in generated code and not as surface syntax. Other
places may come later. Questions 2–5 are open.

### 2026-12-04, PR #69
The owner accepted the proposals for questions 2–5:
- `typeof(e)` does not evaluate `e`.
- It is allowed only where `e`'s names are in scope.
- Its type comes from `e` alone, with literal defaults.
- `typed<T>()` is left out for now.

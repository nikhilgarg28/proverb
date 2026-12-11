# Expressions as generic arguments

- **Kind:** design
- **Status:** later
- **Rules:** `types.param.const`, `types.param.logical`, `types.param.perm`

## Scope

A generic argument that is an expression cannot be written bare:
`read_one<1/2>(p)` is read as two comparisons and rejected. The parser
accepts a name or a literal bare, as `<f>`, `<N>` and `<1>`, and any
expression in braces, as `<{1/2}>`, `<{n + 1}>`, `<{a.len}>`, `<{x < y}>`
and `<{g(a, b)}>`. It also accepts a block with statements there. No rule
of the specification gives the braced form or says what may stand in it.

The work is the rules and examples for a generic argument that is not a
name or a literal.

## Questions it must answer

1. Is the braced form the language's form? The owner leans to it.
2. Which expressions may stand in the braces, for each kind of parameter?
   A const parameter takes literals, constants, const parameters and
   operators over them (`types.param.const`). A logical parameter of a
   runtime type takes a variable or a named constant only, so that
   comparing two types needs no arithmetic (`types.param.logical`). A
   logical parameter of a function that ends as a permission index could
   take what an index takes, which is already an expression
   (`types.param.perm`).
3. Is a block with statements rejected there?
4. Is any bare form accepted beyond a name and a literal, such as a field
   path?
5. What does the error for `read_one<1/2>(p)` say? Today it is the error
   for a chained comparison.
6. When a call writes some of a function's parameters and leaves the rest
   to its arguments, as `cell_ref<1>(p)` writes the fraction and not the
   type, how are the written ones matched to parameters? No rule says.

## Where

[spec/02-types.md](../spec/02-types.md), type parameters; the parser in
`compiler/crates/syntax`.

## Log

### 2026-12-01, RFC 0003

Found while writing the examples of RFC 0003, under which a call may have
to write a fraction. The owner thought the braced form could work, asked
whether it works for other kinds of expression, and asked for this to be
tracked on its own. The parser was tried on the forms listed under Scope;
nothing past parsing was run.

It does not block RFC 0003: that RFC's examples write names and literals,
and otherwise pass the permission with `#`.

### 2026-12-01, set aside

The owner will settle later which expressions each kind of generic
parameter takes, and asked that it stay out of RFC 0003. Status is now
`later`. Question 6 was added: RFC 0003's examples write one parameter of
several, and the specification has no rule for a call's written generic
arguments at all.

### 2026-12-01, less depends on it

RFC 0003 no longer writes a generic argument anywhere: an index that
nothing determines is an ordinary argument, where any expression is
already written. What is left for this issue is const parameters, types,
and question 6.

### 2026-12-11, RFC 0058

[RFC 0058](../design/rfcs/0058-const-parameters.md), a draft, proposes
answers to questions 1 to 5 for const parameters (`types.arg.const`). The
braced form is the form. In it stands a constant expression, which may be
a block with statements and names no generic parameter. A const parameter
is written alone, and `<{N + 1}>` is rejected (the owner's decision C2 in
[const-parameters](const-parameters.md)). No bare form is added beyond a
name, a literal and a negated number. Logical and permission parameters,
and question 6, are not addressed by it.

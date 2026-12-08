# Defaults for generic parameters

- **Kind:** design
- **Status:** later
- **Rules:** `types.param.const`, `types.param.logical`, `types.param.perm`, `mem.trusted`

## Scope

A generic parameter that declares the value it takes when a call or a use
of a type does not give one: `f: Frac = 1` on a function, `A = System` on
a type. The language has no such thing. The parser accepts a default that
is a type, as in `struct V<T, A = System>`, and no rule gives it a
meaning; it rejects a default that is a value, as in `f: Frac = 1`.

The owner intends to add it. Two uses are known. A read of a wholly owned
cell would not name its fraction: `*cell_ref(p)` for `*cell_ref(p, 1)`.
There the fraction is an ordinary logical parameter, so the work covers a
default for an ordinary parameter as well as for a generic one. And a
collection that is generic in its allocator would be written without one
where the system allocator is meant.

The work is an RFC with rules and examples.

## Questions it must answer

1. Which kinds of parameter may declare a default: a type, a const, a
   logical value?
2. On which declarations: functions, types, interfaces, implementations?
3. What takes precedence when something else also fixes the parameter: an
   argument, a written type argument, a permission passed with `#`?
4. May a default mention an earlier parameter?
5. What may a default be? This meets the question of which expressions a
   generic argument may be
   ([generic-argument-expressions](generic-argument-expressions.md)).
6. How does a diagnostic show an argument that came from a default?

## Where

[spec/02-types.md](../spec/02-types.md) and
[spec/07-generics.md](../spec/07-generics.md); the parser in
`compiler/crates/syntax`.

## Log

### 2026-12-01, RFC 0003

Raised by the owner while deciding how a wholly owned cell is read under
RFC 0003, which has every such read write its fraction. The owner chose to
write the 1 for now, to add defaults for generic parameters later, and to
keep that out of RFC 0003. The parser was tried on the two forms under
Scope; nothing past parsing was run.

### 2026-12-01, the fraction became an argument

RFC 0003 now has an index that nothing determines passed as an ordinary
logical parameter and not as a generic argument. Scope was widened to
defaults for ordinary parameters.

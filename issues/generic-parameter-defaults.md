# Defaults for generic parameters

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0027 on 2026-12-09, recorded on PR #131
- **Blocks:** RFC 0027; defaults in the end-to-end subset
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

The work is an RFC with rules and examples:
[RFC 0027](../design/rfcs/0027-generic-parameter-defaults.md) answers
questions 1 to 6 below.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | May an ordinary logical parameter declare a default (`fn read<T>(p: Ptr<T>, f: Frac = 1)`)? Blocks `litmus-packages/gen-default/ordinary-logical-parameter.open.json` | (a) Yes, trailing, for erased parameters only. (b) No; declare the parameter generic (`fn read<T, f: Frac = 1>`) | (b): the generic form already has the default, and default arguments are a larger question. **Decided (b)** |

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

### 2026-12-09, RFC 0027

The owner asked for defaults now, in the end-to-end subset. RFC 0027
drafted: every kind of generic parameter, on every declaration but `impl`
headers, trailing, earlier parameters only, checked once; at a call a
default is taken only for a parameter nothing else fixes, after the
body's inference. D1 left to the owner.

A fresh review of the draft (2026-12-09) found that inference could fix
a parameter RFC 0003 keeps to what the call writes, that the order of
defaults and literal fallback was undefined, and that a default's scope
disagreed with `gen.param.scope`. Determined parameters now never take a
default at a call; explicit ones take it after inference and before
literal fallback, and only type parameters outside entries are fixed by
inference; defaults see the whole list and reject forward references.
Traits, implementation members and associated types were stated.

### 2026-12-09, D1 decided

The owner chose (b): defaults only on generic parameters, never on a
function's ordinary inputs. The D1 case is now a rejection.

### 2026-12-09, accepted

The owner accepted RFC 0027 (2026-12-09, 03:46 UTC) together with RFCs
0025, 0026 and 0027, with no further decision.

### 2026-12-09, example fixed and `Self` defaults placed

The owner approved fixing `bound-filled.accept`: `r: &R` takes its
argument by `&`, so the call is `a.mix(&b)` (an expectation change). The
owner also chose that a trait parameter's default that mentions `Self`
is checked where it is taken, at each implementation or bound, the way
where-clauses are, which keeps the RFC's headline example.

# Recursive and nested logical types

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner accepts RFC 0031 with recommendations R1 to R6, 2026-12-09
- **Blocks:** RFC 0031; recursive logical enums in the end-to-end subset (type checking, elaboration, the kernels); RFC 0020 if `Seq`'s representation is recursive
- **Rules:** `types.logical.recursive`, `types.logical.recursive.nested`, `types.logical.recursive.uniform`, `types.logical.recursive.mutual`, `types.logical.recursive.contents`, `types.logical.size`, `logic.fn.total.nested`, `core.decl.inductive`, `types.class.logical`, `logic.fn.total`, `core.syntax.decls`, `core.syntax.terms`

## Question

[RFC 0031](../design/rfcs/0031-recursive-logical-types.md) lets a logical
struct or enum mention itself, nested occurrences included, and makes
every logical type an inductive declaration of the kernel. The owner
decided (2026-12-09) that recursive logical enums, nested ones included,
are in the end-to-end subset. Six choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| R1 | Which logical types become kernel inductive declarations? Blocks `core.decl.inductive` | (a) Every logical struct and enum, replacing the sum/product encoding the kernel adapter uses today (snapshots of runtime types keep it). (b) Only recursive ones | (a): one representation for one source form; the encoding has no fixed point, and two forms would be told apart by every later stage |
| R2 | Does positivity through a container read its private fields? Blocks `types.logical.recursive.nested` | (a) Yes. (b) No: a container with private fields is never nested through | (a): `Tree` with `Seq<Tree>` children, the owner's example, needs it. Changing a private field so a parameter stops being positive then breaks clients, so RFC 0020's "representation may change" holds only among positive representations |
| R3 | May a named logic fn be passed as a value of a logical function type (`List::size_by(ts, tree_size)`)? Blocks the measures of `types.logical.size` over generic types | (a) Yes, a named pure logic fn, fully given its generic arguments, is a value of its function type. (b) Only with a logical lambda, a separate RFC | (a): chapter 5 already passes `p: A -> Prop` arguments; (a) needs no new syntax |
| R4 | May a `perm` record be recursive (an ownership predicate for a linked list)? Blocks nothing in the subset | (a) Not in this RFC. (b) Yes, here | (a): it needs fold and unfold steps for permissions, its own RFC |
| R5 | What may a logical type's type parameter stand for? Blocks `types.logical.recursive`, `core.decl.inductive` | (a) Logical types in `Type` only: not proof types, not runtime types (`List<Snap<u32>>`, not `List<u32>`). (b) Any type, with a runtime argument standing for its snapshot, and `Sort u` parameters for proofs | (a): kernel parameters stay in `Type`, and `types.class.logical` already says every field is logical |
| R6 | When a runtime type can contain itself (through `Box` or `Vec`), is its structural model a recursive logical type, and through `ModelOf`? Blocks nothing in the subset | (a) Decide with the RFC that lets a runtime type contain itself. (b) Decide now | (a): no runtime type can contain itself today |

## Log

### 2026-12-09

Raised with RFC 0031. Before the RFC, the owner was asked whether nested
occurrences belong in the subset and said yes. Agent 3 (elaboration and
core) asked that the RFC state the core rule as kernel well-formedness
plus the eliminators elaboration may use, following Lean 4.

A fresh adversarial review of the first draft found 20 problems. The
revision: uses P0239 (P0237 was taken); replaces a monomorphic `size`
with `size_by` taking element sizes, with generated equations, so
recursion through a container is one function over it with a measure and
needs no closure; makes the structural rule read the declared field type;
treats tuples as nested; fixes universes (parameters in `Type`, motives
universe-polymorphic) and the recursor names and shape, and the kernel
request format; extends the cycle check to logic fns and other items
(induction-recursion); forbids permissions, runtime fields and proofs
about the type itself in a recursive type; leaves positive function-type
fields out; restricts nesting to parameters bounded by `Logical` at most;
lists the kernel prelude additions and generated unfolding equations;
states the dependency on and the tension with RFC 0020; and adds R3, R5
and R6.

Agent 3 reviewed the kernel side: prelude inductives go through the same
admission; `Acc` and `WellFounded` are fixed prelude constants (an indexed
family in `Prop`); prelude constants and recursors may have universe
parameters; the core program format gains the inductive list
(`core.syntax.programs`); snapshots of runtime types keep their encoding;
the kernels are compared on types, constructors and recursors only.

### 2026-12-09, owner accepts

Nikhil accepted RFC 0031 as proposed ("RFC 31 is good"), which takes the
recommended option of every open question: R1 (a), R2 (a), R3 (a), R4 (a),
R5 (a), R6 (a). The rules of chapter 33 are accepted and not yet
implemented.

### 2026-12-26

The generated `size` and `size_by` are called `measure` and `measure_by`, and a
member that the type declares with that name wins
(design/decisions/measure-of-a-type-by-name.md).

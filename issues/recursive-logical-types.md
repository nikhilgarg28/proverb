# Recursive and nested logical types

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0030; recursive logical enums in the end-to-end subset (type checking, elaboration, the kernels)
- **Rules:** `types.logical.recursive`, `types.logical.recursive.nested`, `types.logical.recursive.uniform`, `types.logical.recursive.mutual`, `types.logical.size`, `logic.fn.total.nested`, `core.decl.inductive`, `types.class.logical`, `logic.fn.total`, `core.syntax.decls`

## Question

[RFC 0030](../design/rfcs/0030-recursive-logical-types.md) lets a logical
struct or enum mention itself, nested occurrences included, and makes
every logical type an inductive declaration of the kernel. The owner
decided (2026-12-09) that recursive logical enums, nested ones included,
are in the end-to-end subset. Four choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| R1 | Which logical types become kernel inductive declarations? Blocks `core.decl.inductive` | (a) Every logical struct and enum, replacing the sum/product encoding of `Proverb.EnumModel`. (b) Only recursive ones | (a): one representation for one source form; the encoding has no fixed point, and two forms would be distinguished by every later stage |
| R2 | Does positivity through a container read its private fields? Blocks `types.logical.recursive.nested` | (a) Yes, it is a property of the declaration. (b) No, only public fields count, and a container with private fields is never nested through | (a): `Seq` (RFC 0020) has a private representation and `Tree` with `Seq<Tree>` children is the case the owner named. Changing a private field so a parameter stops being positive then breaks clients, which a crate's semver must count |
| R3 | How does a logic fn recurse through a nested container? Blocks `logic.fn.total.nested` | (a) By measure: generated `size`, a container lemma `size_mem`, and a function of the container that hands each element with its membership proof. (b) Structural recursion through nesting, as Lean 4.12+, which needs mutual logic fns or a structural check that reads the container's functions | (a): no mutual recursion is needed, and the kernel needs only `WellFounded.fix`, which measures need anyway |
| R4 | May a `perm` record be recursive? Blocks nothing in the subset | (a) Not in this RFC. (b) Yes, here | (a): an ownership predicate needs fold and unfold steps for permissions, its own RFC |

## Log

### 2026-12-09

Raised with RFC 0030. Before the RFC, the owner was asked whether nested
occurrences belong in the subset and said yes. Agent 3 (elaboration and
core) asked that the RFC state the core rule as kernel well-formedness
plus the eliminators elaboration may use, following Lean 4.

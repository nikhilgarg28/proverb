# Proofs about types that contain themselves

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0108 (PR #497)
- **Blocks:** any fact about the value of a list or tree through `Box` or `Vec`
- **Rules:** `types.snapshot.recursive`, `types.snapshot.recursive.held`, `types.snapshot.recursive.proof`, `types.snapshot.size`, `core.check.snapshot.inductive`, `core.check.snapshot.ptr`, `core.decl.inductive`, `types.logical.model.structural`

## Question

A struct can hold itself through `Box` or `Vec`, and no fact about its value
can be proved. [RFC 0108](../design/rfcs/0108-recursive-types-in-proofs.md)
proposes how proofs see such a value. This is R6 of
[recursive-logical-types](recursive-logical-types.md).

| # | Question | Options | Recommended |
|---|---|---|---|
| Q1 | May proofs see inside a type that contains itself? | (a) Yes. (b) Values can be compared and not opened. (c) No facts, as today | (a). (b) does not let a program prove the field it just wrote |
| Q2 | Which snapshots become named inductive types in the core? This reopens part of R1 of RFC 0031, which kept nested pairs for runtime types | (a) Those of every runtime struct, enum and union. (b) Those of types that contain themselves, with a conversion where generic code meets them | (a): one form for one thing, generic lemmas apply as they are, and types stay short. It changes how both checkers and the search write every snapshot, so it is more work, and it must be measured on std |
| Q3 | What does the logic's `Ptr<T>` take? Needed for Q1 | (a) Nothing: one type of pointers. (b) The identity of `T`. (c) Its model type, as today | (a): source types already keep pointers apart. With (b), a type with a lifetime or another index, a function pointer and a trait value have no identity today, so `Box<&u32>` would lose its snapshot. With (c) the kernels refuse a list through `Box`, because `Box` holds a pointer to its own element type |
| Q4 | A container keeps a type from having a snapshot, for example by a proof about its elements. What is an error? | (a) A fact about a value of the type. (b) Its declaration | (a): the type still runs correctly, and code that proves nothing about it is not affected. A type's own proof field about its own parts is an error at the field in both |
| Q5 | What is the model of a type that contains itself and has no `Model` of its own? | (a) Its snapshot. (b) A recursive logical type made of its fields' models | (a) first: it is simple, and `n.value` still reads as a number. Comparing two such values with `===` then compares addresses too. (b) needs the compiler to look through each container's `Model` |
| Q6 | May two types contain each other, as expressions and statements do? | (a) In a later RFC. (b) In this one | (a): the kernels admit no such pair yet, for logical types either |

## Log

### 2026-12-23

Raised when `Box` and `Vec` began to check (PR #463). A fresh review of the
first draft found that `Box` and `Vec` did not meet its condition: a pointer
and a layout mention the element's snapshot type. It also found that `size`
was not well defined for a type parameter, and that the draft changed R1 of
RFC 0031 without saying so. The second draft answers these, and its form is
admitted by Lean 4.36 with the fields that `Box` and `Vec` have
([spike](../spikes/recursive-snapshots/README.md)). The project's coordinator
put the design after Box and Vec land. The owner has not decided any of Q1 to
Q6.

The same day the owner decided that proofs compute the size and alignment of
a concrete type from its fields, which removes one of the two obstacles in
`Box`. The spike uses that form. Q3 stays, because a pointer's type still
mentions its target.

A fresh review of the second draft found that the identity of a type is not
defined for every type, that dropping an index which a proof mentions leaves
that proof without it, and that the rule about a container's proofs could be
read two ways. The third draft answers these.

### 2026-12-25
The owner asked for a walk through the options and accepted "one new form for all
types", which is the RFC as written, with the recommendation for each of Q1 to Q6
([rfc-0108-accepted](../design/decisions/rfc-0108-accepted.md)). The build starts
after `Box` and `Vec` land (PR #463). It was not measured on std yet, so Q2 comes
back to the owner if std gets slower than its budget.

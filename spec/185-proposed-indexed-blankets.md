# 185. Proposed blanket implementations with bounded lookup

This chapter is a draft for [RFC 0185](../design/rfcs/0185-indexed-blankets.md).
The revisions here would amend chapters 7, 17 and 44 on acceptance.

## Declarations

`gen.impl.no-blanket`, revised. An implementation whose receiver, after
expansion of aliases, is a single type parameter is a blanket. It must be
the sole implementation of a derived trait under the existing rule, or
satisfy `gen.impl.indexed`. Derived traits keep their existing elaboration.

r[gen.impl.indexed]
Only the defining package of an ordinary trait may write a blanket for
it. This does not authorize implementations of compiler-provided classes,
inherent implementations on parameters or new forms of trait head.
All existing rules for determined parameters, class and size bounds,
ordinary arguments, associated definitions, logical indices, signatures,
contracts, permissions and laws apply. A blanket has no priority.

Consider the first ordinary type argument of the trait in declaration
order, skipping logical and constant parameters. Its key is the outer
type constructor in the head after expanding aliases. A nominal type has
its declaration identity as key. A primitive has its written primitive
name, a tuple its arity, and arrays and slices have distinct keys independent
of length. All other forms, a parameter and absence of an argument have
no key. Treat a form whose outer constructor may change on substitution
as having no key. Do not use an associated output as a key.

For each trait in the selected package graph:

1. Allow at most one blanket without a key and at most one blanket per
   distinct key.
2. If any blanket has a key, every nonblanket implementation of that
   trait must also have a key. Otherwise ordinary implementations are
   unrestricted by this rule.
3. Enforce `gen.impl.coherence` across all heads. Freshen variables
   apart. A common finite instance must respect repeated occurrences of
   the same variable. Use an occurs check. Disregard bounds, logical
   indices and associated outputs. Reject an overlap even in an unused
   dependency. Reject before checking bodies.

For example `View<T> for T` overlaps `View<u8> for u8`. It is disjoint
from `View<T> for Wrap<T>` and from `View<Tag<T>> for T`. In either
of the latter comparisons an overlap would require a finite type equal
to a proper part of itself. These three heads cannot all coexist because
the ordinary head lacks a key while the last blanket has one.

## Prerequisites

`core.check.impl.founded`, additional case to the rule in chapter 44.
For a blanket alone, allow one explicit plain trait prerequisite with
exactly the same receiver and ordinary type arguments in order, after
expansion of aliases. The two traits must be different. Neither trait
may have logical or constant parameters in this case. This prerequisite
has no associated bindings. The blanket using the exception has no other
explicit prerequisites. Ordinary parameter class defaults still apply.
No trait targeted by such an edge may itself be the source of such an
edge in the selected graph. All other bounds and all associated definitions
retain their existing checks. In particular this does not allow an
argument to trade places with the receiver. Check inherited requirements
as before. A derived or implicit bound cannot introduce another exception.

## Selection

r[core.check.impl.indexed]
The frontend and Core independently enforce the declaration restrictions,
including coherence, the edge restriction and unused declarations. Apply
the ordinary in-scope evidence rule first. For a fully specified goal
consider the ordinary receiver candidates, the blanket without a key
and the blanket at the goal's first argument key, if any. An abstract
type parameter is rigid. An unresolved inference variable or projection
does not license enumerating keys, committing to an implementation or
assuming absence. Wait for the ordinary inputs to be determined or
require explicit arguments or a bound. Generic evidence must work under
every legal substitution. A missing key on a rigid parameter cannot
match a fixed constructor.

Match full heads by the existing substitution rules. At most one
implementation can match. Require its prerequisites, equalities and
logical proofs exactly as for an ordinary implementation. Failure ends
the search. Check associated types against the selected witness. Core
rechecks the supplied evidence in the declaration environment and
rejects missing, cyclic or inconsistent evidence. No new runtime witness,
logical axiom or evidence construction from method bodies is introduced.

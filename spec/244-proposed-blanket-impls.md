# 244. Blanket implementations

**Draft [RFC 0244](../design/rfcs/0244-blanket-impls.md).** These are
proposed revisions under the existing identifiers.

## Headers

**`gen.impl.no-blanket`** (replacement, including chapter 51). A trait
implementation may have a type parameter alone as its receiver after alias
expansion. The orphan test rules out a foreign trait for such a receiver.
Within the defining crate, write this blanket implementation in the
module that declares the trait. Its parameters obey the ordinary rules, including
`types.param.discard` and `types.class.send`. A bound restricts application.
There is no requirement that every type meet it. The restrictions on
compiler-supplied traits and the rules for per-type derives still apply.

**`gen.impl.coherence`** and **`mod.coherence`** (replace the blanket
restriction). Include blanket implementations in the same overlap test
as every other implementation, across the selected crate graph, before
checking bodies and independently in Core. Compare the receiver and all
ordinary type arguments together with fresh parameters for each header.
Reject if they have a common instance. Expand aliases and use the existing
target and structural model equalities. Repeated parameters have one
substitution. Ignore bounds, associated definitions, indices and const
arguments. Keep `gen.impl.const` and the ban on projections in heads.
Apply `mod.coherence.orphan` unchanged.

**`gen.any.no-impl`** (replace the derived trait exception). A trait value
itself may receive a blanket implementation when its premises hold for
the whole value. Its hidden witnesses provide no premises for that test.
An implementation still cannot name a trait value type. The restrictions
on repacking a destructured witness remain in force.

## Search

**`core.check.impl.founded`** (addition to chapter 44). For a blanket
implementation of `B<A..>` for `T`, a plain bound `T: C<D..>` that is
not already below the head is allowed if the whole goal is not larger
than the head, including the occurrence test. Enter an edge from `B` to
`C` for each such bound, including those in a where clause. Use trait
identities irrespective of arguments. The graph over the selected build
must be acyclic, including self edges. Both checkers enforce this even for
unused declarations. No other step gains this allowance.

## Evidence

**`core.check.evidence`** and **`core.check.trait`** (revise chapters
13 and 89). A named implementation may also prove a requirement at a
type parameter or its abstract associated type if its declared receiver
is a bare parameter. Check the same full substitution, including classes,
indices, bindings and evidence of every premise, as for a concrete
receiver. A bound still proves only the application it gives. Elaboration
uses an in-scope proof of the full requirement first, otherwise the unique
matching head with its obligations. An unresolved inference variable waits.
A failed premise never selects another head. This applies equally to
supertraits, member calls, defaults and laws. No declaration may discharge
its own supertrait requirement through itself.

**`core.ty.assoc`** (revise chapter 89). A projection at such an abstract
receiver can carry named implementation evidence. Check that evidence
before reducing to the substituted definition. A projection justified
only by a bound stays abstract except for known equalities. A dictionary
variable and an implementation witness gain no new logical equality. Substitution
carries the evidence through the projection.

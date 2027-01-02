# 244. Blanket implementations

Nikhil accepted [RFC 0244](../design/rfcs/0244-blanket-impls.md) on 2027-01-01.
The following rules retain their existing identifiers.

## Headers

**`gen.impl.no-blanket`**. A trait
implementation may have a type parameter alone as its receiver after alias
expansion. The orphan test rules out a foreign trait for such a receiver.
Within the defining crate, write this blanket implementation in the
module that declares the trait. Its parameters obey the ordinary rules, including
`types.param.discard` and `types.class.send`. A bound restricts application.
There is no requirement that every type meet it. A blanket cannot replace structural
`Model`, structural `Typed`, the compiler's `Drop` for discardable types,
or its tuple implementations of `Scope` and `ScopeMut`, or the built-in cases of `Fungible`. A written `Drop`
still requires its own declared type. `Copy`, `Discard`, `Send`, `Closed`
and `Logical` remain classes with their own checks. The compiler
alone supplies Rust's `Type`.

**`gen.impl.coherence`** and **`mod.coherence`**. Include blanket implementations in the same overlap test
as every other implementation, across the selected crate graph, before
checking bodies and independently in Core. Compare the receiver and all
ordinary type arguments together with fresh parameters for each header.
Reject if they have a common instance. Expand aliases and use the existing
target and structural model equalities. Repeated parameters have one
substitution. Ignore bounds, associated definitions, indices and const
arguments. Keep `gen.impl.const` and the ban on projections in heads.
Apply `mod.coherence.orphan` unchanged. Include each implementation
generated at a derive and each direct implementation generated for a
closure at its fresh type, including a one-method trait. A template
itself contributes no head. Reject overlap at the generating use.

**`mod.method.clash`**. Apply the existing precedence at each receiver.
At an abstract receiver consult blankets only if its bounds give no method of that name.
Count a blanket method only where its trait is in scope and the premises
hold. An accessible inherent method still wins. Two applicable distinct
traits require qualification, even if one became applicable later.

**`life.lend`**. The methods of `std::lifetime::Lend` and `LendMut` remain in
scope for dot calls without an import. Each trait has an ordinary blanket
implementation for `T: ?Discard + ?Send`. Both still use the trusted
place operations of chapter 10.

**`gen.any.no-impl`**. A trait value
itself may receive a blanket implementation when its premises hold for
the whole value. Its hidden witnesses provide no premises for that test.
An implementation still cannot name a trait value type. The restrictions
on repacking a destructured witness remain in force.

## Search

**`core.check.impl.founded`** and **`core.check.impl.founded.assoc`**
extend [chapter 44](44-proposed-impl-termination.md). Keep every step
already below the head. In a blanket implementation for `T`, plain trait
bounds may only be on `T`. A bound on a different parameter is refused
even if the required trait has no implementations.
For a blanket only, a plain bound or a projection in an associated
definition (including an instantiated default) may also keep the very
same receiver parameter and change the arguments arbitrarily. Keep the
fixed parameter and non-nesting checks. Projected bounds still use the
separate limits of chapter 99.

In the selected graph, draw an edge from the implemented trait to the
requested trait for every plain bound and definition step whose receiver
is not strictly smaller by chapter 44, including ordinary implementations.
Also draw edges to supertraits and trait where requirements, including
those on `ModelOf<Self>`. Ignore arguments when identifying vertices.
Mark each step needing the new allowance. Reject any cycle containing a
marked edge, even without a use. Report the declaration closing the cycle
in dependency order and show its path, including the marked step. Check
again in Core for the requirements represented there.

**`core.check.trait.acyclic`**. Independently reject a cycle of implementations
supporting their own supertrait or trait where requirements. Follow all
implementations in each requirement's evidence, including nested premises,
by declaration identity across substitutions. Check at the declarations
before using their laws. Retain the checks of chapters 99 and 138 for
associated requirements carrying laws, logical definitions and constants.

## Evidence

**`core.check.evidence`** and **`core.check.trait`**. A named implementation may also prove a requirement at a
type parameter or its abstract associated type if its declared receiver
is a bare parameter. Check the same full substitution, including classes,
indices, bindings and evidence of every premise, as for a concrete
receiver. A bound still proves only the application it gives. Elaboration
uses an in-scope proof of the full requirement first, otherwise the unique
matching head with its obligations. An unresolved inference variable waits.
A failed premise never selects another head. This applies equally to
supertraits, member calls, defaults and laws. No declaration may discharge
its own supertrait requirement through itself.

**`core.ty.assoc`**. A projection at such an abstract
receiver can carry named implementation evidence. Check that evidence
before reducing to the substituted definition. A projection justified
only by a bound stays abstract except for known equalities. A dictionary
variable and an implementation witness gain no new logical equality. Substitution
carries the evidence through the projection.

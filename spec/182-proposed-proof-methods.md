# 182. Methods on proofs of declared propositions (proposed)

[RFC 0182](../design/rfcs/0182-proof-methods.md) proposes these additions.
They are inactive until accepted.

r[logic.proof.method]
An inherent `impl` may target a proof of a direct application of a
declared `prop`. The defining crate of the proposition owns the methods
as in `mod.impl.package`. The header must cover all arguments. After
resolution and ordinary type argument inference, it repeats the family's
generic binders and its proposition parameters as fresh impl binders, in
order, up to renaming, with the same types and bounds. Every argument is
its corresponding binder. There are no additional binders, restrictions,
computed arguments or specializations. In particular `impl @(P(0))` is
invalid for `prop P(i: Nat)`. Both proof spellings in `syntax.type.proof`
denote the same target.

r[logic.proof.member]
Only pure `logic fn` members with a plain by-value `self` first parameter
are permitted. A runtime function or a permission step in such an impl
is an error at the member. Allow every result permitted for the
corresponding free pure logic function under `logic.fn.kinds`. It may be
a proof, a proposition or a logical value. The declaration's indices
are in scope exactly as parameters of the free function. The rules for
a proof match and a witness-free binding (`logic.prop.match.proof`,
`logic.prop.match.let`) are unchanged. `Self` denotes the proof type in
the header. Members may have their own
generics, ordinary parameters and proof obligations. The usual signature
visibility, spec restatement, termination and proof elimination rules
apply. Two methods with the same resolved family and name are duplicates
(P0219), even in different modules or with renamed arguments. Distinct
families can use the same name.

r[logic.proof.lookup]
For a proof receiver, resolve `h.m(...)` from its stated proposition.
Use the sources of `logic.call.infer.proposition`, including the
instantiated proposition of a returned fact or field.
Strip parentheses and use the resolved declaration of the outer
`prop` application and the method name. Propositional `p || q` already
denotes the library family `Or(p, q)` under `logic.prop.or`. The method
must be visible under
`mod.vis.method`. No import of the method is necessary. Re-exporting
the family does not create a new declaration. The receiver is never
borrowed or dereferenced. There is no lookup by constructor, expected
result, equivalence proof, representation or unfolding. A proof of an
abstract `p: Prop`, an arbitrary logical predicate call or a formula
without a declared family has no such method. Missing methods are P0203.
This adds no qualified member syntax or trait implementations.

r[logic.proof.result]
A call returning a proof supplies its instantiated proposition for the
next call. Other results use the ordinary rules of their result type.
In particular a result of type `Prop` is a proposition and supplies
no evidence of it.
A simple immutable local initialized directly from such a call retains
that result for receiver lookup, subject to the usual scope and version
rules. Use the values captured at the binding. In particular an
annotation giving only an abstract proposition exposes only that
proposition.

r[logic.proof.apply]
A selected call checks as a call to the corresponding pure logic function.
Bind the impl arguments to the receiver's resolved family arguments.
These arguments still have to be admissible at the impl and logic call
under `logic.level.param`, `mach.type.arg` and the usual scope and index
restrictions. A uniform header does not make every instantiation legal.
An inadmissible argument fails the call without trying another method.
Use the receiver once as the first proof argument. Explicit method
generics apply only to the method's own parameters. Infer the rest
from the remaining arguments under `logic.call.infer`, keeping the
receiver binding fixed. Repeated indices must agree under
`logic.call.infer.agree`. Check each argument, every bound, the
`needs` entries and the result as for the free function. Missing evidence is
an ordinary proof obligation. The method name and receiver introduce
no equality or proof search step.
The same translation applies inside the logical parts of executable
functions. A call checks its method body at the declaration and consumes
the signature at use sites under the usual opacity rules. For
`logic.unfold.context` and `logic.unfold.lookup` the canonical receiver
constructor is the resolved proposition declaration, never the shared
proof form `@`. The receiver and application erase as for the free function.
They cannot select runtime control flow or extract a witness into data.

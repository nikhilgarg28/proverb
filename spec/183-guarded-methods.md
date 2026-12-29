# 183. Conditions on methods

[RFC 0183](../design/rfcs/0183-guarded-methods.md) extends chapters 7
and 17. It uses the ordinary function grammar in chapter 30.

r[gen.trait.condition]
A trait method's `where` predicates are additional requirements of that
method alone. They may constrain the receiver, enclosing parameters or
method parameters even if the subject occurs nowhere else in the method
signature. Apply the ordinary rules for bounds, including associated
types and compiler-checked bounds. Check every use, including conversion to a function pointer, against the declaration
after substitution, including through a default, a concrete implementation
or a generic bound. The caller supplies each requirement. The declaration,
contract and body may use those facts. Other members and the enclosing
implementation receive none of them. This applies equally to runtime
functions, logical functions and laws.

r[gen.trait.omission]
An unguarded required method must always be provided. For each missing
method with its own conditions and no default, establish that no legal
instantiation can meet its conditions at this implementation. Include the
implementation's requirements and well-formedness, the trait arguments,
associated definitions, and every method parameter. Use one substitution
throughout. Consider all extensions permitted by the orphan rules. The
only evidence of absence is a contradiction for every possible case.
An unknown result, including exhaustion of the search budget, requires a
body. An absent body supplies no evidence and cannot be selected. The
rules for associated types and inherited bodies are unchanged.

For example, the implementation of `Borrow<T> for (T,)` repeats
`where Self: Eq, T: Eq` on each equality law. A concrete implementation
for `u32` borrowing `u32` repeats `where Self: Eq, u32: Eq`. Do not
promote either condition to the implementation header.

Within the method a positive condition implying Discard strengthens
a parameter declared with `?Discard` in the enclosing scope. The
relaxation remains effective outside the method. The conflict between
Copy and an explicit relaxation on the same declaration is unchanged.

## Checking absence

Substitute known terms. Normalize a projection only with its determining
evidence. Incompatible rigid constructors or conflicting determined
outputs close a case. Test structural requirements under the most
permissive assignment only when failure implies failure for every
assignment. For example a move-only nominal type without a Copy derive
cannot acquire Copy by specializing a type argument.

For a fixed receiver constructor and a complete set of possible providers,
consider every matching header, including compiler-provided, derived and
general implementations. Freshen binders, respect repeated variables and
check prerequisites with the same substitution. An impossible conjunct
closes the case. All alternatives must close to establish absence. A free
type parameter can be a new type in a downstream crate. Failure to
resolve an abstract goal or a trial substitution cannot close a case.

For example, even for fixed `W<T>`, a condition `Self: Mark<Q>` can
hold later through a downstream implementation for a local argument
`Q`. Rejecting an implementation missing the method is necessary in
this case. Account for intrinsic evidence even without a source header.

A successful concrete instantiation refutes absence. An implementation
need not find one to report a missing method. Use the limits of `core.check.impl.founded.limit` on projection
normalization. Check cheap rigid contradictions first. In residual
search use declaration order for conditions and implementation order
in the resolved program for candidates. Delay unresolved subjects
until a substitution fixes them. Charge at most 16,384 candidate
intersections and prerequisite visits in total per missing method,
including nested attempts. Count a cached result as the work it
replaces. Leave unresolved projections and unsupported index
equalities open. Recheck
negative conclusions when a relevant declaration or implementation set
changes, including a previously empty set.

## Example

```proverb
trait View<Q> {
    fn view(&self) -> &Q;
    fn compare(&self, q: &Q) -> bool where Self: Eq, Q: Eq;
}
```

A caller with just `K: View<Q>` may use `view`. A caller also proving
`K: Eq` and `Q: Eq` may call `compare`. The two bounds may come from
different scopes. They never create a new trait implementation.

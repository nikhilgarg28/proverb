# 186. One logical view (proposed)

Proposed by [RFC 0186](../design/rfcs/0186-logical-project.md).
Inactive until accepted.

r[logic.project]
The standard library exports `std::logical::Project` with this interface.

```proverb-loose
pub trait Project: Logical {
    type Target: Logical;
    logic fn projection(self) -> Target;
    logic fn injective(a: Self, b: Self, same: @(a.projection() === b.projection())) -> @(a === b);
}
```

This is an ordinary coherent implementation with one target.
Every implementation checks its law. Users can invoke it explicitly.
A same-named local trait has no effect on conversions.

r[logic.project.use]
At an ordinary positional argument in logical code, first use the
ordinary rules. Let annotations, result positions and proof obligations
do not initiate this conversion. When the
formal type has a known, different outer data type, the source is a
logical value, and the single target selected from the source by `Project` matches,
check the argument as a single call to its `projection`. Type arguments within
that outer type can be inferred in the ordinary way. A free formal type
variable takes the original type. Do not project the operands of equality
to find a common type. Do not project a runtime place, a permission or
evidence to satisfy an obligation. A result is never converted back.

For a logical method or index, direct receiver lookup takes priority.
Only on absence, try the operation on the unique target once. A named
method with a bad argument, an inaccessible method or an ambiguous
selection remains an error. No inserted call is itself a site for
projection. Evaluate the original expression once. A second view must
be written. The usual method visibility, bounds and proof obligations
apply at the operation. The law is available to call, never searched
for at the use site. The conversion adds no automatic theorem about
the image of the view.

Resolve the inserted call by the identity of the standard trait member
`Project::projection`, even when an inherent method has that spelling. No
import is required for the conversion itself. An explicit dot call keeps
its usual visibility and precedence rules. Select the implementation
from the source alone. Evidence from an in-scope bound
`X: Project<Target = Y>` suffices. Treat the call as written when checking
termination and collecting dependencies, including inside `projection` itself.

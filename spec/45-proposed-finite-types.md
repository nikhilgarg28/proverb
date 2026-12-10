# 45. Proposed: finite types (RFC 0045)

**The rule in this chapter is from
[RFC 0045](../design/rfcs/0045-finite-types.md), which is proposed.** When
it is accepted, `types.decl.finite` moves to chapter 2 beside
`types.struct` and `types.enum`.

r[types.decl.finite]
A struct, enum or union holds its runtime fields and payloads inline, so
none may hold a value of its own type except behind a pointer: following,
from a declaration, the types its runtime fields and payloads hold inline
never leads back to it. A struct or enum holds inline the arguments for
the parameters that it holds inline; arrays, slices and tuples hold
their parts inline; a pointer and a function type hold nothing inline;
logical fields and logical types hold nothing. An associated type
`<X as Tr<B..>>::N` holds inline every part of `X` and `B..`, and each
type that an implementation of `Tr` defines `N` to be holds inline, or
the trait's default for an implementation that takes it. The check runs
once over the declarations, with no instantiation, so it rejects a type
that might be finite at every use when some implementation defines an
associated type that the type holds to hold the type itself.

```
enum Chain { End, Link(u32, Chain) }       // error: Chain holds Chain
enum List { Nil, Cons(u32, Ptr<List>) }    // a pointer holds nothing inline

trait Shape { type Out; }
struct Holder<T: Shape> { out: T::Out }    // error: Holder holds Shape::Out,
impl Shape for u8 { type Out = Holder<u8>; } // which holds Holder
```

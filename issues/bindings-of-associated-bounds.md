# Where the binding in an associated type's bound isn't used yet

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `gen.assoc`, `core.check.impl.founded`

## Task

With

```proverb-loose
trait Whole { type Item; type Part: Source<Item = Self::Item>; fn start(&self) -> Self::Part; }
```

a bound `W: Whole` also brings `W::Part: Source<Item = W::Item>`. The compiler
adds it to a function as if a `where` clause said it. Three correct programs
are still refused with P0200 or P0225:

1. A member of `impl<W: Whole> First for Both<W>` that uses the binding for `W`.
   The bound would belong to the implementation, and there a binding may not
   name an associated type (`core.check.impl.founded`).
2. A default member of `Whole` itself that uses the binding for `Self`.
3. `n.child().child()` with `trait Node { type Item; type Child: Node<Item = Self::Item>; .. }`.
   A trait is followed once inside itself, since the types have no end.

If the core resolved such a binding from the trait's declaration, as it does
for a type parameter's own bound, all three would work, and no function would
need the extra bound. That changes the core's rules.

**Done when** the three programs check, and an implementation that disagrees
with the binding is still refused.

## Log

### 2027-01-01

Filed with the change that checks these bindings on implementations. Before it,
they were read and ignored.

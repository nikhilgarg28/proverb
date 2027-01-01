# Laws of implementations and supertraits: three gaps

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `core.check.trait`, `gen.trait.contract.restate`

The review of #1191 found these. The first two are older than that PR.

## 1. An implementation that states another law gets P0907

```proverb-loose
open logic fn one(n: Nat) -> Nat { n + 1 }
open logic fn two(n: Nat) -> Nat { n + 2 }
trait Law { logic fn m(a: Nat, h: @(one(a) === 3)) -> @(a === a); }
impl Law for u32 { logic fn m(a: Nat, h: @(two(a) === 3)) -> @(a === a) { _ } }
```

Refusing it is right, but the message calls it a bug in the compiler. The type
checker compares only the fixed parts of the two propositions, and leaves calls
to the core, since an implementation may write a logic fn's body out. The same
happens where the trait says `model!(a)` on a snapshot, which is `a` itself, and
the implementation says `<u32 as Model>::model(a)`.

The elaborator should compare each law's type with the trait's at the
implementation's arguments, and report P0200 at the member that differs. The
core's error alone isn't enough to say so: it also stands for real bugs.

## 2. Two bounds on one trait lose its supertrait's laws

```proverb-loose
trait Low<const N: usize> { open logic fn top() -> Nat; logic fn small() -> @(Self::top() <= N); }
trait Up<const N: usize>: Low<N> { logic fn q() -> @(Self::top() <= N + 1); }
logic fn f<T: Up<8> + Up<4>>() -> @(<T as Low<4>>::top() <= 5) { <T as Up<4>>::q() }
```

This is P0312, and P0200 in a run-time function, though it is right. With
`Up<4>` alone it passes. Type arguments (`T: R2<bool> + R2<u32>` with
`trait R2<B>: R1<B>`) do the same. The core tells the two apart. The elaborator
has to look a supertrait up with its arguments too.

## 3. A law about an associated type's model can't be implemented

`<Self::Item as Model>::model(a)` needs `type Item: Model`, and an
implementation is then refused with P0219. The core accepts such laws (RFC 0220),
so only programs given to it directly reach them.

## Log

### 2026-12-31, PR #1191
Raised by its review.

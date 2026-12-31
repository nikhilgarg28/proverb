# RFC 0230: Unions, type parameters and associated types without bytes

- **Status:** proposed
- **Issue:** issues/phantom-unions-and-parameters.md
- **Supersedes:** none

## Summary

`Phantom` marks a type that takes no bytes at run time. Today a struct can derive it, and an enum. This RFC makes three
more things possible, or says what they mean:

1. A union may derive `Phantom`, with any number of variants.
2. The bound `Phantom` on a type parameter or an associated type is checked, and code may rely on it.
3. A union of unknown variant may be dropped if dropping it does nothing in any variant.

It also corrects RFC 0217, which says "enum" where only a union works. An enum of two variants stores a tag.

The first two are built on an unmerged branch, and `Mutex<T>` runs on top of them. The compiler on main already accepts
the third for types whose drop is known to do nothing. Accepting this RFC authorizes merging that build after review.

## Motivation

A `Mutex<T>` holds a word and the value (RFC 0217). Whoever may touch the value needs its `Right`. While the lock is free,
the right lies at the word, and while somebody has the lock, nothing lies there. So the type of what lies at the word has
two cases:

```proverb
#[derive(Phantom)]
pub union Lies<D: Phantom> {
    Here(D),
    Away,
}

impl<v: CellId, T: ?Discard> Protocol<u32> for Guards<v, T> {
    type Deposit = Lies<Right<v, T>>;

    // While the word is 0, the lock is free and the right lies there.
    open logic fn brings(word: Snap<u32>, d: Lies<Right<v, T>>) -> Prop {
        word === 0 ==> matches!(d, Lies::Here(_))
    }
}
```

No program ever asks a `Lies` which case it is. The word tells that, and a proof connects the two. As an enum it would
need a tag, which is a second copy of the word, and nobody could update both in one atomic step.

`std::cell` also has to state that a deposit takes no bytes, whatever the protocol:

```proverb
pub trait Protocol<T> {
    type Deposit: Phantom + ?Send;
    ..
}
```

On main this bound is accepted and means nothing. `type Deposit = u32;` passes, and so does `u32` as the argument for
`D: Phantom`. An atomic step would then have to move four bytes that no instruction moves.

## Design

### A union that derives `Phantom`

A union is an enum whose tag is logical (`types.union`): proofs see the variant, and nothing is stored for it. If the
payloads take no bytes either, the whole union takes none.

```proverb
struct Word { value: u32, lies: Lies<Token> }   // 4 bytes
```

Every payload must be `Phantom`. An enum may derive `Phantom` with one variant at most, because the tag of a second one is
stored. The compiler refuses such an enum already, and the rule didn't say so.

Nothing changes in how a union is used (`ops.union`). To take the payload out, a program proves which variant it has:

```proverb
#[attr(Erase)]
fn unwrap<D: Phantom>(p: Lies<D>) -> D
    needs(@(matches!(p, Lies::Here(_))))
{
    match p {
        Lies::Here(d) => d,
        Lies::Away => unreachable(_),
    }
}
```

So a permission can't be made out of an `Away`.

### The bound on a parameter or an associated type

`D: Phantom` and `type Kept: Phantom` now say something on both sides:

- **Where the type is given,** it must be `Phantom`. `pass<u32>(3)`, `type Kept = u32;` and `impl Rule<u32> for W` for a
  `trait Rule<D: Phantom>` are errors (P0225).
- **Where it is used,** a value of type `D` or `<R as Rule>::Kept` counts as one without bytes. It can be a field of a
  `Phantom` struct, and a parameter or result of an erased function.

Generic code compiled once for all types and code compiled for one type agree then: neither passes anything for such a
value. A tuple or an array of `Phantom` types is `Phantom`, which the compiler does already and the rule didn't say.

A `where` clause can't add the bound to an associated type later, as in `where <T as Rule>::Kept: Phantom`. The author of a
trait that is meant for types without bytes writes it in the trait. Today only `Copy` can be asked for in this way, and
for `Phantom` the clause was accepted and not checked.

This relies on `gen.trait.contract`: the methods of an implementation have exactly the bounds that the trait gives them.
The compiler doesn't check that yet. That is a hole of its own on main, for every class, and it is being fixed separately.

### Dropping a union of unknown variant

`ops.union` says that a union may be dropped only where its variant is known. The reason is that the right cleanup has to
run. When no variant has any, there is nothing to choose, and the compiler on main accepts it. The rule now says so.

A lock needs this. When `try_lock` fails, it gets back a `Lies` of which it knows nothing, and lets it go. What may have
been lost is a permission, which may always be dropped if its type isn't linear.

A linear payload, one with a `drop`, and one of a type parameter that isn't `Copy` still need the variant. An assignment
over a union follows the same rule, since it drops the old value. For a `drop` and for a type parameter main refuses with
an internal message (P0907). The build has to give an ordinary error.

An erased function runs no code, so it can't drop a value of a type parameter either. `fn.erase` now says that.

### RFC 0217

`cell.right.shared` says that an enum may be a deposit "and its variant is then a logical value". That is the description of
a union, so it now says union, and that `Deposit` has the bound `Phantom`. `cell.right.step` says that `Shown` has no bytes,
so it gets the bound too. Nothing else of the two rules changes.

## Rules

| Rule | Examples |
|---|---|
| `types.class.phantom` | `litmus-packages/phantom-parts/union-of-permissions.accept.json`, `litmus-packages/phantom-parts/union-with-bytes.reject.json`, `litmus-packages/phantom-parts/enum-of-two-variants.reject.json`, `litmus-packages/phantom-parts/unknown-variant-read.reject.json`, `litmus-packages/phantom-parts/parameters-and-associated-types.accept.json`, `litmus-packages/phantom-parts/argument-with-bytes.reject.json`, `litmus-packages/phantom-parts/associated-type-with-bytes.reject.json`, `litmus-packages/phantom-parts/trait-argument-with-bytes.reject.json`, `litmus-packages/phantom-parts/where-on-an-associated-type.reject.json`, `litmus-packages/phantom-parts/arrays-and-nested-unions.accept.json` |
| `fn.erase` | `litmus/perm-struct/erase-ghost-split.accept.prvb`, `litmus-packages/phantom-parts/erased-drop-of-a-parameter.reject.json` |
| `ops.union` | `litmus-packages/phantom-parts/dropped-when-nothing-happens.accept.json`, `litmus-packages/phantom-parts/dropped-when-one-has-cleanup.reject.json`, `litmus-packages/phantom-parts/dropped-when-linear.reject.json`, `litmus-packages/phantom-parts/dropped-at-a-type-parameter.reject.json`, `litmus-packages/phantom-parts/assigned-when-nothing-happens.accept.json` |
| `values.drop.union` | `litmus-packages/phantom-parts/dropped-when-nothing-happens.accept.json`, `litmus-packages/phantom-parts/dropped-when-one-has-cleanup.reject.json`, `litmus-packages/phantom-parts/dropped-when-linear.reject.json`, `litmus-packages/phantom-parts/dropped-at-a-type-parameter.reject.json` |
| `cell.right.step` | `litmus-packages/cells/local-word-that-shares-a-value.accept.json`, `litmus-packages/cells/load-of-a-free-lock.reject.json` |
| `cell.right.shared` | `litmus-packages/cells/claim-given-back.accept.json`, `litmus-packages/cells/deposit-that-stays-on-its-thread.reject.json` |

### What was run

With the unmerged compiler, 13 of the 16 new examples give the verdict in their name for the reason that they name.
`dropped-when-one-has-cleanup`, `dropped-at-a-type-parameter` and `erased-drop-of-a-parameter` are refused, but with an
internal message (P0907), which the build has to replace. `Lies` takes no bytes in a struct on the C, LLVM
and Cranelift backends. A `Mutex` built on it runs right on all three, also with several threads. The examples of
`cell.right.shared` are from RFC 0217 and stay as they were.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A program that gives a type with bytes for a `Phantom` bound was accepted and is now refused. Nothing in std did. |
| Contracts, logic and proofs | None. A union is an enum in proofs, as before. |
| Ownership and permissions | A type can say that a permission is there or not, without storing which. |
| Erasure and runtime behavior | A value of a parameter with the bound is erased in generic code too. |
| Modules, compilation and caching | None. |
| C interoperability | None. A `Phantom` type has no form in C. |
| Diagnostics | P0225 for a type given for such a bound, and P0264 as today for a derive. |
| Trust model and Lean model | No new trust. The Lean core model gets the two conditions, on the arguments and on the declaration. |

## Alternatives

**Use an enum and drop its tag when it derives `Phantom`.** A `match` on it would then need a proof, while on every other
enum it needs none. That is what `union` means, so the word should be there.

**Let the right lie there always, and prove that nobody uses it.** Then two owners of one right exist, and each step has to
show that it is the one who may use it. This is what the permission is for.

**Make `Lies` a type that the compiler knows.** It would work for `Mutex` alone. A library with a protocol of three cases
would need another.

**Refuse to drop a union of unknown variant, as the rule says today.** Then a failed `try_lock` has to prove which case it
got, and a union of two integers can't go out of scope.

## Prior art

Rust has `PhantomData<T>` and types of size zero, and no trait that says that a type has none. Its unions have no proof of
the variant, so reading one is `unsafe`. Verus has `tracked` enums, which exist only in proofs. They are close to
`Lies`: a `match` on one is allowed in proof code only.

## Unresolved questions

[The issue](../../issues/phantom-unions-and-parameters.md) asks for the owner's acceptance.

The build comes with `Mutex<T>` in one PR. It has the check in the type checker, the core and the Lean model, an example for
each new error, and the comparisons of both type checkers and both cores.

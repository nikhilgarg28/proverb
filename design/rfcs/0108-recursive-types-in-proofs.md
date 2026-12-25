# RFC 0108: Proofs about types that contain themselves

- **Status:** accepted
- **Issue:** issues/recursive-types-in-proofs.md
- **Supersedes:** none

## Summary

A struct may hold itself through `Box` or `Vec`:

```proverb
#[derive(!Discard)]
struct Node { value: u32, next: Option<Box<Node>> }
```

Such a list can be built, read, matched and freed. No fact about its value
can be stated or proved, not even that `node.value` is what the program just
wrote there.

This RFC gives such a type a snapshot, like every other runtime type. Proofs
can then read its fields, match on it, compare two of them, and describe the
whole list with a recursive logic fn. It answers R6 of
[recursive-logical-types](../../issues/recursive-logical-types.md), which
[RFC 0031](0031-recursive-logical-types.md) left for the time when a runtime
type could contain itself. The owner accepted it on 2026-12-25
([rfc-0108-accepted](../decisions/rfc-0108-accepted.md)).

That authorizes the rules of
[chapter 108](../../spec/108-proposed-recursive-types-in-proofs.md) and the
revisions that chapter lists. One of them reopens part of R1 of RFC 0031:
snapshots of runtime types will no longer keep their encoding as nested
pairs. None of it is built. What was run is at the end.

## Motivation

With `Box` and `Vec` in std, the first data structures people write are lists
and trees. Today this is refused, though it is plainly true:

```proverb
fn one(x: u32) -> (n: Node) gives(@(n.value === x)) {
    Node { value: x, next: None }
}
```

The compiler says that it does not support facts about values of this type
yet. A library author cannot say what `push_front` does to a list, or that an
insertion keeps a tree sorted.

## Design

### What programs can say

Fields and matches work as they do for any struct:

```proverb
fn one(x: u32) -> (n: Node) gives(@(n.value === x), @(n.next === None)) {
    Node { value: x, next: None }
}
```

A logic fn describes the whole list. `Box::value` is the value in a box, as
it is today. The function has to end, and the search does not find out why by
itself, so it says so:

```proverb
#[decreases(Node::size(n))]
logic fn values(n: Snap<Node>) -> List<Snap<u32>> {
    match n.next {
        None => List::Cons(n.value, List::Nil),
        Some(b) => {
            // Node::size(n) is more than the size of its box ..
            let node = Node::size_eq(n);
            let some = Option::size_eq_Some(b, |b| Box::size_by(b, Node::size));
            // .. which is more than the size of the node in it
            let less = Box::smaller(b, Node::size);
            List::Cons(n.value, values(Box::value(b)))
        }
    }
}

// what `values` says of a node with another behind it
logic fn values_of(v: Snap<u32>, b: Snap<Box<Node>>, n: Snap<Node>, e: @(n.value === v), next: @(n.next === Some(b)))
    -> @(values(n) === List::Cons(v, values(Box::value(b))))
{
    prove!(_) by |g: Goal| g.open(names!(values)).substitute().check()
}

fn push_front(list: Box<Node>, value: u32) -> (r: Box<Node>)
    needs(&Heap, &Abort, &mut Global)
    gives(@(values(Box::value(snap!(r)))
        === List::Cons(snap!(value), values(Box::value(snap!(list))))))
{
    let r = Box::new(Node { value, next: Some(list) });
    let p = values_of(snap!(value), snap!(list), Box::value(snap!(r)), _, _);
    r
}
```

`size` and its equations are given by the compiler, as RFC 0031 gives them to
logical types. `Box<T>` does not know the size of a `T`, so its size takes a
function that does: `Box::size_by(b, f)`. The fields of `Box` are private, so
`Box` states the one lemma that callers need: `Box::smaller(b, f)` proves
`f(Box::value(b)) < Box::size_by(b, f)`. `Vec` has one for the element at
`i`, given `i < len`.

### Which types get one

A type that contains itself has a snapshot when every container between it and
itself only stores it. The compiler reads the container's fields, private ones
too, as RFC 0031 does for logical types (R2). For `T` in `Box<T>` and `Vec<T>`:

| Field | Allowed? | Why |
|---|---|---|
| `value: Snap<T>`, `slots: List<Snap<Slot<T>>>` | yes | stores values of `T` |
| `ptr: Ptr<T>` | yes | an address, which says nothing about a `T` |
| `at: @(ptr.loc() === a)` | yes | about the pointer |
| `sized: @(n === layout_size<T>())` | yes | about the type's size, which is a number |
| `counted: @(l === len)` | yes | about fields without a `T` |
| `run: LiveRun<T, a, c, l>` | yes | stores `T`, and no field in it needs `a`, `c` or `l` |

So lists, two-child trees, trees with a `Vec` of children, and scopes that
refer to a parent (`parent: Option<Ref<k, Scope<k>>>`) all work. These do not:

- **A container with a proof about what it stores.** This includes
  `NonEmpty<T> { items: Vec<T>, ok: .. }` with a proof that `items` is not
  empty, although that says nothing about any one element.
- **A container that stores a function from its element,** such as a
  predicate `T -> Prop`.
- **An array of itself,** `[Option<Box<Node>>; 4]`. The snapshot of an array
  is a list with a proof of its length, so it is a case of the first. A later
  RFC can give arrays another form.
- **A container that gives a field to a part as an index the part has a proof
  about:** `Tagged<T, n>` with a proof about `n`, inside a struct whose field
  is that `n`.
- **Two types that contain each other,** and a type that contains itself at
  other arguments (`Nest<(T, T)>` inside `Nest<T>`). RFC 0031 leaves both out
  for logical types. Syntax trees want the first (Q6).

Such a type still compiles and runs. Only a fact about its value is an error,
and the message names the field in the way (Q4).

A proof field about the type's own parts is different, because the field is
itself such a fact:

```proverb
struct Bst {
    key: u32,
    left: Option<Box<Bst>>,
    right: Option<Box<Bst>>,
    sorted: @(below(left, key) && above(right, key)),   // error, here
}
```

The proposition talks about `Bst` values before `Bst` is defined. The kernels
do not allow that, and RFC 0031 refuses it for logical types. The invariant
goes in a logic fn, and a wrapper keeps the two together:

```proverb
struct Tree { key: u32, left: Option<Box<Tree>>, right: Option<Box<Tree>> }

#[decreases(Tree::size(t))]
logic fn sorted(t: Snap<Tree>) -> Prop { .. }

struct Bst { tree: Tree, ok: @(sorted(snap!(tree))) }
```

### What it means in the core

Today the snapshot type of a struct is written out as nested pairs, all the
way down. For a type that contains itself that would never end. This RFC
changes three things.

**Snapshots get names.** Each runtime struct, enum and union has one inductive
type for its snapshot, with one constructor per variant. `Node`'s is

```text
inductive Node.snap
  | mk (value : u32.snap) (next : Option.snap (Box.snap Node.snap ..))
```

admitted by `core.decl.inductive`. Both kernels already implement that rule,
nested types included. The parameters are the type parameters and whatever
else the fields mention: the layout of `T`, the id of the allocator
(`A::id()`), or an index such as `n` in `Spent<a, n>`, which has a proof about
it. An index that no field mentions, such as the location in
`Claim<K, I, G, i>`, is left out.

**The logic has one type of pointers.** `Box<Node>` has a field of type
`Ptr<Node>`. In the logic, `Ptr` takes the model type of its target, and the
kernels refuse a type that is defined through such a use of itself. This RFC
drops the parameter: a pointer's snapshot is its address and what else the
machine knows of it. Programs still cannot mix up `Ptr<u8>` and `Ptr<Node>`,
because the source types keep them apart (Q3).

**A layout is computed from the fields, not from the snapshot.** `Box` has a
proof that its block is `layout_size<T>()` bytes. Today that is
`Layout.size` of the snapshot type, which has the same problem, and is
unsound: a union and an enum with the same variants have equal snapshot types
and different sizes. The owner has decided the fix, on 2026-12-23: proofs
compute the size and alignment of each concrete type from its fields, and a
type parameter has its layout as a variable of its own. A pointer's layout
asks nothing of its target. So the layout of `Node` is known before its
snapshot type is declared, and the box inside it is about a number. This RFC
builds on that and does not specify it.

### What gets better, and what it costs

A type like `Vec<Box<T>>` becomes a name applied to arguments, where today it
is every field of both structs. That growth made std run out of memory. Now
it is held off by sharing equal terms.

A struct that is a pair is equal to the pair of its fields without a proof
step, in both kernels. The Rust kernel does not do this for named types, and
Lean does. Proofs that rely on it need the Rust kernel to learn it, or a
`match`. The search and the elaborator read snapshots as pairs in many places
and change with this. The effect on std's time is not measured.

### Why it is sound

No assumption is added. Each snapshot type is a declaration that both kernels
check, and they refuse the bad cases themselves: the condition above only
gives a better message. A snapshot is made by applying a constructor to the
snapshots of parts that already exist, so it is finite. A box owns its
contents, so no box is put inside itself.

## Rules

| Rule | Examples |
|---|---|
| `types.snapshot.recursive` | `litmus/types-recursive/list-fields.accept.prvb`, `litmus/types-recursive/list-wrong-value.reject.prvb` |
| `types.snapshot.recursive.held` | `litmus/types-recursive/tree-in-vec.accept.prvb`, `litmus/types-recursive/parent-scope.accept.prvb`, `litmus/types-recursive/array-of-itself.reject.prvb`, `litmus/types-recursive/proof-about-length.reject.prvb` |
| `types.snapshot.recursive.proof` | `litmus/types-recursive/invariant-in-a-wrapper.accept.prvb`, `litmus/types-recursive/proof-about-children.reject.prvb` |
| `types.snapshot.size` | `litmus/types-recursive/values-of-a-list.accept.prvb`, `litmus/types-recursive/recursion-without-measure.reject.prvb` |
| `core.check.snapshot.inductive` | `litmus/types-recursive/list-fields.accept.prvb`; what a kernel must refuse is in its own corpus |
| `core.check.snapshot.ptr` | `litmus/types-recursive/list-fields.accept.prvb`, `litmus/types-recursive/parent-scope.accept.prvb` |

The two `core` rules have only an accepted example each. No program can make
the compiler write a declaration that breaks them, so what they refuse is
tested on the kernels' own programs in `litmus-chapter13`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A private field of a generic struct now matters to clients that nest through it, as RFC 0031's R2 decided for logical types. |
| Contracts, logic and proofs | `size` and `size_by` on runtime types. A type that contains itself and has no `Model` of its own has its snapshot as its model (Q5). |
| Ownership and permissions | None. A permission's snapshot is still a description. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | One declaration per generic struct or enum, checked with its crate. |
| C interoperability | None. |
| Diagnostics | A planned code, P0291, for a type left out: at a fact about its value, or at its own proof field. It names the field. |
| Trust model and Lean model | No new assumption. The Lean model and the Rust checker both change how they write snapshot types, pointers and layouts. |

## Alternatives

**Keep refusing.** Nothing to build. Lists and trees can be used and never
verified.

**An opaque snapshot.** A list has a snapshot that can only be compared.
This is easy to build, but `n.value === x` stays out of reach.

**Inductive types only for types that contain themselves,** with nested pairs
for the rest. Less changes at first. But `Box<T>` in generic code would have
one form and the box inside `Node` another, so each use needs a conversion
and a proof that it loses nothing.

**Look at a container only through its public view,** so that `Box<Node>`
holds a `Node` and nothing else. Private proofs and pointers would not matter
then. But a snapshot leaves nothing out (`types.logical.snapshot`), and
`into_inner` needs the claim that this would drop.

**A pointer that takes the identity of its target,** `typeid<T>()`. It keeps
two pointer types apart in the logic too. But a type with a lifetime or other
index, a function pointer and a trait value have no identity today, so
`Box<&u32>` would lose its snapshot, or every type would need an identity.

**An axiom** that such a type equals its unfolding. It is short, and it adds
trust for something the kernels can check.

**A logical index written by hand,** `Node<values: List<Snap<u32>>>`. The tail has
other values than the whole, so the type contains itself at other arguments,
and each node must carry its tail's list as a field.

## Prior art

Lean and Coq define such types as inductive types, with these conditions on
where the type may stand. Dafny lets a datatype contain itself through a
sequence, with a built-in order for recursion. Verus does the same for Rust
types and allows `Box`. Creusot reads a Rust `Box<T>` as its contents.

## Unresolved questions

[recursive-types-in-proofs](../../issues/recursive-types-in-proofs.md) has
the options for each. The owner accepted the recommendations.

| | Question | Answer |
|---|---|---|
| Q1 | May proofs see inside a type that contains itself? | Yes |
| Q2 | Does every snapshot become a named inductive type, or only these? | Every one |
| Q3 | Does the logic's `Ptr<T>` drop its parameter? | Yes. Q1 needs it to stop naming the model of `T` |
| Q4 | A type cannot have a snapshot because of a container. What is an error? | Only a fact about its value |
| Q5 | What is the model of a type that contains itself? | Its snapshot |
| Q6 | May two types contain each other? | Later |

Order of work, after `Box` and `Vec` land:

1. Layouts computed from the fields (RFC 0112, accepted), then `Ptr` without
   a parameter.
2. The Lean model writes snapshots as named types, with corpus programs.
3. The Rust checker and the search do the same, compared with Lean on every
   stored program. std's time and memory are measured before and after. If
   std gets slower than its budget, Q2 comes back to the owner.
4. Type checking finds the types left out, and names the field.
5. `size` and `size_by`, then the lemmas in `Box` and `Vec`. RFC 0031 gives
   them to logical types, and that part of it is not built yet either.

What was run: [spikes/recursive-snapshots](../../spikes/recursive-snapshots/README.md),
Lean 4.36 on copies of `Box` and `Vec` written by hand, with all their fields.
It admits the proposed form and refuses eight others. The program that shows
two different sizes as equal is there too, with what it printed. The examples
in this RFC have not run, and the Rust kernel was not tried.

Two fresh reviews, of the first and the second draft, each found that `Box`
did not meet the rules as written. This third draft answers the second:
pointers without a parameter, which indices are kept, what a container's
proofs may mention, and the full proof of the list example. It has not been
reviewed again.

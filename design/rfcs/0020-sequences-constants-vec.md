# RFC 0020: Sequences in `std`, named logical constants, and `Vec`

- **Status:** proposed
- **Issue:** issues/sequences-constants-vec.md
- **Supersedes:** none

## Summary

Three things stand between the standard library and a growable array that
a client can reason about. This RFC proposes each of them.

1. **`Seq<A>` is ordinary library code.** The specification names `Seq` as
   a logical type "declared by the specification and not by its source"
   (`mod.std.builtin`) and uses `len`, indexing, `push`, `update` and
   `take` on it, with lemmas such as `Seq::push_len`, but defines none of
   them. This RFC declares `Seq` in the source of `std::logical`, as a
   logical type with a private representation, and gives its functions and
   lemmas. Every function is defined and every lemma is proved; nothing
   about sequences is trusted.
2. **A named logical constant.** `types.param.logical` lets a logical type
   argument be "a variable or a named constant", and the specification
   writes `Raw<SYS>` and `Allocator<SYS>`. No item declares a logical
   constant: `const.item` is for plain runtime data. This RFC adds
   `logic const NAME: T = term;`.
3. **`Vec<a, T>`.** RFC 0003 decides that there is one family of containers
   and that each takes its allocator at every call that may allocate or
   free. It does not give `Vec` a model or the contracts of its methods.
   This RFC gives both, stated over `Seq`.

Accepting this RFC authorizes the rules of
[chapter 24](../../spec/24-proposed-sequences-constants-vec.md), the
removal of `Seq` from the list of `mod.std.builtin`, and the declarations
of `Seq`, `SYS` and `Vec` in `std` as written here. It changes no accepted
program. It depends on RFC 0003 for the allocator's `Needs` and for the
single family of containers; the owner accepted that RFC on 2026-12-08,
and pull request 114 records it.

Nothing in this RFC has been run. Its examples are paper examples. What
was run is a set of probes against `main` at 715732c, which show what the
compiler accepts today; they are listed under
[Unresolved questions](#unresolved-questions).

## Motivation

A client of a vector wants to state what it holds:

```
fn fill<a: AllocId, A: Allocator<a>>(v: &mut Vec<a, u32>, alloc: &mut A) -> (r: Result<(), u32>)
    needs(&A::Needs, @(model(v).len() === 0))
    gives(@(match r { Ok(_) => model(final(v)) === Seq::empty().push(7).push(8), Err(_) => true }))
```

Three parts of that signature have no definition today.

- `model(v)`, `.len()`, `Seq::empty()` and `.push(..)`. `Seq` has no
  declaration and no rule says what its operations mean. The compiler does
  not translate `Seq<A>` in a logical signature, or `s.len()` and `s[i]`
  in a proposition.
- `Vec<a, u32>` at the system allocator is `Vec<SYS, u32>`, and `SYS`
  cannot be declared: `const SYS: AllocId = ..` is rejected because
  `AllocId` is not plain data, and `logic const` does not parse.
- The contract of `push`. `mem.containers` gives `push` a signature and no
  `gives` block.

## Design

### Sequences

A program uses a sequence through functions and lemmas:

```
logic fn tail_kept(s: Seq<Int>, x: Int, i: Nat, h: @(i < s.len()))
    -> @(s.push(x).len() === s.len() + 1 && s.push(x)[i] === s[i])
{
    Seq::push_old(s, x, i, h)
}
```

`Seq<A>` is declared in `std::logical`, for a logical type `A`. It is a
logical struct with one private field, so a client cannot take a sequence
apart (`mod.vis.fields`). The field holds a logical enum, private to the
module, that is either empty or a sequence followed by one more element;
recursion over it is structural (`logic.fn.total`). Because every `logic fn` is opaque
outside its declaring module (`logic.fn.opaque`), a client reasons with the
lemmas below and never with the representation, which may therefore change
without changing a client.

The functions, all pure `logic fn`s:

| Function | Result | Meaning |
|---|---|---|
| `Seq::empty()` | `Seq<A>` | The sequence of no elements |
| `s.push(x)` | `Seq<A>` | `s` followed by `x` |
| `s.pop()` | `Seq<A>` | `s` without its last element; empty where `s` is empty |
| `s.len()` | `Nat` | The number of elements |
| `s[i]` | `A` | Element `i`. Needs a proof of `i < s.len()` |
| `s.update(i, x)` | `Seq<A>` | `s` with element `i` replaced; `s` itself where `i >= s.len()` |
| `s.take(n)` | `Seq<A>` | The first `n` elements; `s` itself where `n >= s.len()` |
| `s.skip(n)` | `Seq<A>` | What is left after the first `n`; empty where `n >= s.len()` |
| `s.concat(t)` | `Seq<A>` | `s` followed by `t` |

`s.slice(lo, hi)` is `s.take(hi).skip(lo)`, defined in the library from
the functions above. Further functions (`contains`, `map`, `first`,
`last`) follow the same pattern and need no rule. No definition subtracts
one `Nat` from another: `pop` is a function of its own, and the lemmas
below state lengths with sums.

**Indexing is partial, and the proof is part of the term.** `s[i]` is
`Seq::at(s, i, h)` with `h: @(i < s.len())`. Written `s[i]`, the proof is a
hole (`logic.hole`), found at the point where the index is written. The
facts at that point are those of the enclosing code, proof parameters
included. Inside a proposition they also include what the proposition has
already established on the way to the index:

| Position of `s[i]` | Facts added for its hole |
|---|---|
| The right of `p ==> q` | `p` |
| The right of `p && q` | `p` |
| The right of <code>p &#124;&#124; q</code> | `!p` |
| The body of `forall` or `exists` | The bound variables, and nothing about them |
| An arm of a logical `match` | The arm's constructor equation |
| A `gives` entry | The `needs` entries and the earlier `gives` entries |

So `forall |i: Nat| i < s.len() ==> s[i] === t[i]` is well formed where
`s.len() === t.len()` is known, and `s[i] === 0` alone is rejected unless
`i < s.len()` is a fact there. Order matters: `i < s.len() && s[i] === 0`
is well formed and `s[i] === 0 && i < s.len()` is not.

This makes `==>`, `&&` and `||` dependent where their right side indexes:
the right side is checked, and its index proofs are built, under the
assumption the left side supplies. That is the only change to those
connectives. A proposition with no index means what it meant, and to
`linear` an index term is an atom like any other call, whatever proof it
carries. The specification says nothing today about facts inside a
proposition, so no accepted rule changes; S2 asks for this explicitly. Two indexings with equal sequence and
index are equal terms whatever their proofs, since any two proofs of one
proposition are the same.

The reason for a proof and not a total function: a total `s[i]` must
return some value of `A` when `i` is out of range. `A` may be a type with
no values (`Snap<!>`), and the empty sequence of such a type exists, so a
total index would produce a value of an empty type and with it a proof of
anything. `update`, `take` and `skip` return sequences and are total
without that problem (`logic.ops.total` already says so for `update`).

The lemmas, each a `logic fn` with a body that `std` proves:

| Lemma | States |
|---|---|
| `Seq::empty_len()` | `Seq<A>::empty().len() === 0` |
| `Seq::push_len(s, x)` | `s.push(x).len() === s.len() + 1` |
| `Seq::push_last(s, x)` | `s.push(x).len() === s.len() + 1 && s.push(x)[s.len()] === x` |
| `Seq::push_old(s, x, i, h)` | `s.push(x).len() === s.len() + 1 && s.push(x)[i] === s[i]`, given `h: @(i < s.len())` |
| `Seq::pop_len(s, h)` | `s.pop().len() + 1 === s.len()`, given `h: @(s.len() > 0)` |
| `Seq::pop_push(s, i, h)` | `s.pop().push(s[i]) === s`, given `h: @(i + 1 === s.len())` |
| `Seq::push_pop(s, x)` | `s.push(x).pop() === s` |
| `Seq::update_len(s, i, x)` | `s.update(i, x).len() === s.len()` |
| `Seq::update_past(s, i, x, h)` | `s.update(i, x) === s`, given `h: @(i >= s.len())` |
| `Seq::update_same(s, i, x, h)` | `s.update(i, x).len() === s.len() && s.update(i, x)[i] === x`, given `h: @(i < s.len())` |
| `Seq::update_other(s, i, j, x, h, ne)` | `s.update(i, x).len() === s.len() && s.update(i, x)[j] === s[j]`, given `h: @(j < s.len())` and `ne: @(i !== j)` |
| `Seq::take_len(s, n, h)` | `s.take(n).len() === n`, given `h: @(n <= s.len())` |
| `Seq::take_at(s, n, i, h)` | `s.take(n).len() === n && s.take(n)[i] === s[i]`, given `h: @(i < n && n <= s.len())` |
| `Seq::take_past(s, n, h)` | `s.take(n) === s`, given `h: @(n >= s.len())` |
| `Seq::skip_len(s, n, h)` | `s.skip(n).len() + n === s.len()`, given `h: @(n <= s.len())` |
| `Seq::skip_at(s, n, i, h)` | `s.skip(n).len() + n === s.len() && s.skip(n)[i] === s[n + i]`, given `h: @(n + i < s.len())` |
| `Seq::skip_past(s, n, h)` | `s.skip(n) === Seq::empty()`, given `h: @(n >= s.len())` |
| `Seq::concat_len(s, t)` | `s.concat(t).len() === s.len() + t.len()` |
| `Seq::concat_left(s, t, i, h)` | `s.concat(t).len() === s.len() + t.len() && s.concat(t)[i] === s[i]`, given `h: @(i < s.len())` |
| `Seq::concat_right(s, t, i, h)` | `s.concat(t).len() === s.len() + t.len() && s.concat(t)[s.len() + i] === t[i]`, given `h: @(i < t.len())` |
| `Seq::ext(s, t, len, each)` | `s === t`, given `len: @(s.len() === t.len())` and `each: @(forall \|i: Nat\| i < s.len() ==> s[i] === t[i])` |

A lemma about an element states the length it relies on first, joined by
`&&`. The length bounds the index on its right by the position rule, so
each statement is well formed on its own, and its caller receives the
length fact with the element fact. Where a term is long, `Seq::at(t, i,
proof)` may be written with the proof given.

`ext`, `pop_len` and `pop_push` are what let a client reason and recurse
without the representation: a recursive function over a sequence takes
`#[decreases(s.len())]` and steps with `pop`.

`logic.hole.narrow` stands: a hole calls no lemma, and there is no
procedure for sequences. A proof about sequences names its lemmas.

**The snapshot of an array or slice.** `types.logical.snapshot` says an
array or slice snapshots to a `Seq` of element snapshots. That stays, and
the `Seq` it names is this one. The core's own terms for the content of an
array or slice place (`core.check.element`: length, element, update,
range) are the same functions: element is `at`, range is `slice`. How the
compiler finds the declarations is the question of the language-items
proposal (draft, pull request 113); under it they are language items.

### Named logical constants

```
// std/alloc
#[derive(Logical, Copy)]
pub struct AllocId { key: Nat }                    // the field is private

pub logic const SYS: AllocId = AllocId { key: 0 };

impl Allocator<SYS> for System { type Needs = Heap; .. }
fn main() -> u32 needs(Heap) { let mut v: Vec<SYS, u8> = Vec::new(); .. }
```

`logic const NAME: T = term;` declares a named value of a logical type. It
is an item, with visibility like any other. `term` is a pure logical term:
it may call pure logic fns and name earlier logical constants, and no
constant's term reaches itself.

- It is a term of the logic. It may appear wherever a pure logical term
  may: in a proposition, in a logic fn, as an index of a permission type
  and in a logical binding in runtime code, as `model(v)` may. It has no
  storage and no value at run time. No new rule keeps it out of runtime
  values: its type is logical, and the existing typing rules do.
- It is a "named constant" for `types.param.logical`: it may be written as
  a logical type argument. Two type arguments that are constants are equal
  when they are the same declaration. `Vec<SYS, T>` and `Vec<a, T>` are
  the same type only where `a` is that parameter's own instance; nothing
  is proved to compare them.
- It is opaque, as a logic fn is (`logic.fn.opaque`): its type is known
  and its value is not. For chapter 22 it is a free pure logic fn of no
  arguments: `unfold!(NAME)` proves `NAME === term`, and
  `logic.unfold.helpers` says where it may be written, which is the
  declaring module and its descendants.
- Equality of type arguments is by declaration and equality of terms is
  by proof, and the two can differ. Where a module can prove `A === B`
  for two constants, `Tagged<A>` and `Tagged<B>` are still different
  types. A permission index is a term, compared by proof
  (`perm.index-eq`), so `Block(A, ..)` and `Block(B, ..)` agree there.
  This is the existing split between `types.param.logical` and
  `types.param.perm`; C2 asks for it explicitly.

`SYS` is opaque to every client because `AllocId`'s field is private and
the constant does not unfold outside `std::alloc` and its descendants. An allocator written in
Proverb obtains its identity from a step of `std::alloc` that also gives
`@(id !== SYS)`, which that module proves from the representation.

There is no form without a value. A bare `logic const X: T;` would assert
that `T` has a value, and for `T = @False` that is a proof of anything.

### `Vec`

`Vec<a, T>` is the container of `mem.containers`, under the name RFC 0003
gives it. Its fields are those of that rule. What this RFC adds is its
model and the contracts of its methods.

```
impl<a: AllocId, T: ?Discard> Model for Vec<a, T> {
    type M = Seq<ModelOf<T>>;
    logic fn model(s: Snap<Self>) -> M { .. }      // element i is model_of(s.init.values[i])
}
```

Every type has a model (`types.logical.model`), so the implementation has
no bound on `T`. The model has as many elements as the vector; that is
what `len`'s contract says. `Vec::cap(v: Snap<Self>) -> Nat` is a public
logic fn, the number of elements the buffer can hold. The methods, with `m` for `model(self)` on entry and `m'` for
`model(final(self))`:

| Method | Needs | Gives |
|---|---|---|
| `Vec::new() -> (v: Self)` | | `model(v) === Seq::empty()` |
| `len(&self) -> (n: usize)` | | `n === m.len()` |
| `is_empty(&self) -> (r: bool)` | | `r <==> m.len() === 0` |
| `capacity(&self) -> (n: usize)` | | `n === Self::cap(self)`, `n >= m.len()` |
| `get(&self, i: usize) -> (e: &T)` | `i < m.len()` | `model(e) === m[i]` |
| `get_mut(&mut self, i: usize) -> (e: &mut T)` | `i < m.len()` | `model(e) === m[i]`, `m' === m.update(i, model(final(e)))` |
| `push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> (r: Result<(), T>)` | `&A::Needs` | `Ok(_)`: `m' === m.push(model(x))`. `Err(y)`: `m' === m` and `snap(y) === snap(x)` |
| `pop(&mut self) -> (r: Option<T>)` | | `Some(x)`: `m' === m.pop()` and `m'.push(model(x)) === m`. `None`: `m.len() === 0` and `m' === m` |
| `reserve<A: Allocator<a>>(&mut self, alloc: &mut A, extra: usize) -> (r: Result<(), ()>)` | `&A::Needs` | `m' === m`; `Ok(_)`: `Self::cap(final(self)) >= m.len() + extra` |
| `clear(&mut self)`, where `T: Discard` | | `m' === Seq::empty()` |
| `deinit<A: Allocator<a>>(self, alloc: &mut A)` | `m.len() === 0` | |

- `push` hands the value back on failure, so that a linear `T` is never
  lost. No method aborts. A caller that would rather stop writes
  `v.push(&mut sys, x).or_abort()`, which needs `&Abort` (RFC 0003).
- `pop` and `get` never allocate and take no allocator.
- Methods that take or give a slice (`extend`, `as_slice`) wait for the
  model of a slice place in contracts and are not in this table; see V1.
- `deinit` needs no `&A::Needs`: returning memory needs only the block
  (RFC 0003, "free needs none").
- A `Vec` is `!Discard`. It has no `Drop`, no `Clone` and no `Default`. An
  indexing operator (`v[i]`) is `get` or `get_mut` under `fn.accessor`, and
  this RFC does not change those rules.
- `Vec::new` allocates nothing. Its buffer pointer is a pointer no cell is
  reached through, its block is `Block(a, _, 0)`, which `mem.alloc.block`
  lets a program create from nothing, and its two ranges are empty
  (`mem.empty`). The specification has no function that makes such a
  pointer; see V2.

## Rules

Every rule is new and proposed, in
[chapter 24](../../spec/24-proposed-sequences-constants-vec.md), except
`mod.std.builtin`, which is revised as that chapter's last section says.

| Rule | Examples |
|---|---|
| `logic.seq` | `litmus-packages/logic-seq/lemmas-prove-content.accept.json`, `litmus-packages/logic-seq/representation-is-private.reject.json` |
| `logic.seq.index` | `litmus-packages/logic-seq/index-under-implication.accept.json`, `litmus-packages/logic-seq/index-after-conjunct.accept.json`, `litmus-packages/logic-seq/index-before-conjunct.reject.json`, `litmus-packages/logic-seq/index-without-bound.reject.json` |
| `logic.const` | `litmus-packages/logic-const/named-in-a-proposition.accept.json`, `litmus-packages/logic-const/runtime-type.reject.json`, `litmus-packages/logic-const/no-value.reject.json` |
| `logic.const.arg` | `litmus-packages/logic-const/type-argument.accept.json`, `litmus-packages/logic-const/two-constants-differ.reject.json` |
| `logic.const.opaque` | `litmus-packages/logic-const/unfolded-in-its-module.accept.json`, `litmus-packages/logic-const/unfolded-outside-its-module.reject.json` |
| `mem.vec.model` | `litmus-packages/mem-vec/get-within-the-model.accept.json`, `litmus-packages/mem-vec/get-past-the-end.reject.json`, `litmus-packages/mem-vec/push-returns-the-value.accept.json` |
| `mod.std.builtin` | `litmus-packages/logic-seq/lemmas-prove-content.accept.json`, `litmus-packages/logic-seq/representation-is-private.reject.json` |
| `types.param.logical` | `litmus-packages/logic-const/type-argument.accept.json`, `litmus-packages/logic-const/two-constants-differ.reject.json` |
| `logic.unfold.application` | `litmus-packages/logic-const/unfolded-in-its-module.accept.json`, `litmus-packages/logic-const/unfolded-outside-its-module.reject.json` |
| `mem.containers` | `litmus-packages/mem-vec/get-within-the-model.accept.json`, `litmus-packages/mem-vec/get-past-the-end.reject.json` |

The chapter's tables of functions, lemmas and methods are the normative
ones; those in this RFC repeat them. What `update`, `take` and `skip` do
out of range is library behaviour that a client sees through the lemmas
`update_past`, `take_past` and `skip_past`, and has no rule of its own.
`logic.ops.total` already states it for `update`.

The cases that use `logic const` are marked as awaiting its grammar.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Seq` becomes a declared type of `std::logical` and leaves `mod.std.builtin`. `logic const` is a new item kind. `Vec` implements `Model` where its element does |
| Contracts, logic and proofs | An index in logical code carries a bound, found as a hole with the facts its position supplies; `==>`, `&&` and <code>&#124;&#124;</code> are dependent where their right side indexes. Existing contracts that index, such as `range_at`'s `r.values[i - lo]`, need the length of what they index as a fact, which the memory permissions must then state. No procedure is added to holes. Lemmas about sequences are called by name |
| Ownership and permissions | None for `Seq` and `logic const`: both are pure. `Vec`'s fields and its `!Discard` class are those of `mem.containers` |
| Erasure and runtime behavior | A sequence and a logical constant erase entirely. `Vec`'s methods compile to what their bodies say; the model adds no field |
| Modules, compilation and caching | A logical constant is an item like a logic fn: its type is its interface, and its term is private to its module unless unfolded there |
| C interoperability | None |
| Diagnostics | Two new errors: an index whose bound is not established, showing the bound, the facts at that position and the gap; a logical constant with no value. The first follows `design/diagnostics.md` for a proof that cannot be found |
| Trust model and Lean model | No new trust. The sequence functions the core uses for array and slice content become the library's, so the model's built-in simplification of element, update, range and length terms must either be derived from the library's definitions or be shown to agree with them. See S4 |

## Alternatives

- **`Seq` stays built in, with its operations and lemmas fixed by the
  specification.** That is today's text made complete. Every lemma is then
  an axiom of the trusted checker, and a wrong one is unsound with nothing
  to catch it. A library definition is checked like any other code.
- **A public representation.** Clients could then recurse structurally
  and prove their own lemmas by cases. It fixes the representation for
  good: a later change (say, to a function from indices) would break every
  such client. `ext`, `pop` and `pop_push` give the same power.
- **A sequence as a length and a function from indices.** Extensionality
  becomes an axiom about functions, `push` and `update` build closures,
  and a sequence of an empty type needs a function into it. It does make
  `map` and comprehension direct, which the proposal gets by recursion.
- **A total index with a default.** Needs every element type to have a
  value, so `Seq<Snap<!>>` and sequences of proofs are excluded or
  unsound.
- **An index returning an option.** Sound and total, but every use then
  matches on the result, including under a bound that is already known.
- **`const` extended to logical types.** One item kind then holds runtime
  plain data and erased logical values, and `const.expr` (no calls,
  integer operators only) fits neither a struct of `Nat` nor a call of a
  logic fn.
- **A logic fn of no arguments as a type argument.** `Raw<AllocId::sys()>`
  blurs "never an expression" in `types.param.logical`: some calls would
  be allowed and others not.
- **A `logic const` without a value.** Rejected above: it asserts that its
  type has a value.
- **`Vec`'s contracts over lengths only**, as the skeleton in PR 100 had
  them. A client could then prove that an index is in bounds and nothing
  about what it reads.

## Prior art

- Dafny's `seq<T>` is built in with built-in axioms; indexing is partial,
  with a well-formedness obligation discharged in the context of
  enclosing guards. The position table above is that rule made explicit.
- Lean's `List` is an ordinary inductive type and its lemmas are proved.
  `xs[i]` takes a proof found by a tactic, with `xs[i]?` and `xs[i]!` as
  the option and default forms.
- Verus's `Seq<A>` is an axiomatized specification type; `Ghost` constants
  and `spec const` name logical values.
- Rust's `Vec<T, A>` stores its allocator, and `push` aborts when
  allocation fails; `try_reserve` is the fallible form. Zig's
  `ArrayListUnmanaged` takes the allocator at each call, as here.

## Unresolved questions

Each is a row of the
[decision issue](../../issues/sequences-constants-vec.md), with what it
blocks and a recommendation.

- **S1.** Is `Seq` library code with a private representation, as
  proposed?
- **S2.** Is an index partial, with the facts of its position?
- **S3.** The list of functions and lemmas: is anything missing that the
  first clients (`Vec`, `Range`, slices, strings) need?
- **S4.** The core's sequence terms. Does the core keep its own
  simplification of length, element, update and range, proved to agree
  with the library in Lean, or does it use the library's definitions
  through language items? The choice does not change what is true of a
  sequence. It does change which holes succeed without a named lemma, so
  it is the owner's, and it is settled with the build, in the model first.
- **C1.** Is `logic const` the item, always with a value?
- **C2.** Are two type arguments that are constants equal by declaration,
  whatever can be proved of their values?
- **V1.** `Vec`'s method table and contracts.
- **V2.** How `Vec::new` gets a pointer that no cell is reached through.
- **V3.** A vector of a zero-sized type.

What was observed on `main` at 715732c, by compiling probe programs with
`proverb elab`:

- `logic fn l(s: Seq<Nat>) -> Nat { s.len() }` is rejected: "arguments on
  this logical type or value" are not translated.
- A recursive logical enum is rejected by the core checker ("a cycle
  without size-change descent"), and a recursive logic fn over one is not
  translated. The proposal's representation needs both.
- `logic const SYS: AllocId;` is a syntax error.
- A struct with a proof or permission field, and a value of type `Ptr<T>`,
  are not translated, so no `Vec` method compiles.

Implementation sequence, each step in the Lean model before the compiler:
recursive logical enums and structural recursion over them; `Seq<A>` in
logical signatures and the partial index with its position facts;
`logic const` through parsing, resolution, types and the core; `Seq` and
its lemmas in `std::logical`, each lemma checked; then `Vec` once the
memory permissions of `std::mem` compile. Each proposed example becomes a
test when its stage can run it.

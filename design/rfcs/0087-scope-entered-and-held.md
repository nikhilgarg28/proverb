# RFC 0087: What a `using` block knows, and RFC 0030 in the chapters

- **Status:** accepted
- **Issue:** issues/scope-entered-and-held.md
- **Supersedes:** none
- **Depends on:** RFC 0030 (`using` blocks), RFC 0080 (permissions as structs), RFC 0041 (`gen.trait.contract.restate`, proposed in `spec/41-proposed-range-loops.md`)

## Summary

RFC 0030's rules lived in a proposed chapter. This RFC moves them into
chapters 4, 6, 7, 8, 10, 13, 14, 18 and 30 with the same meaning, and deletes
`spec/32-proposed-using-blocks.md`. It also adds what the owner decided
on 2026-12-19, while the rules were being built:

```proverb
trait Scope {
    type Key: Logical;
    type Inside<k: Key>;
    type Held<k: Key>: ?Discard + Fungible;     // was Deed<k> (S1, S4)

    // what entering states about the value it gave (S2)
    logic fn entered<k: Key>(s: ModelOf<Self>, x: ModelOf<Inside<k>>) -> Prop;

    fn enter(&self) -> (k: Key, x: Inside<k>) gives(Held<k>, @(Self::entered::<k>(self, x)));
    fn exit<k: Key>(&self) needs(Held<k>);
}

let mut n = 5u32;
using n.lend_mut() as mut r {
    prove!(model!(r) === 5u32);   // a RefMut's model is the place's when the lend began (S3)
    r.deref_mut() = 7u32;         // after this, nothing relates model!(r) to the place;
}                                 // final!(r) is the value at the end
```

Accepting this RFC authorizes:

- a second trait, `ScopeMut`, for scopes that need their place
  exclusively (S8). `LendingMut<T>` implements it and not `Scope`;
- the chapter text of design PR #228: RFC 0030's rules moved into the
  chapters, worded for RFC 0080;
- `Scope::entered`, with the `enter` contract above. `Lending<T>` and
  `LendingMut<T>` define it as `x === s.value` and restate `enter` with it
  unfolded. The built-in tuple scope's `entered` is the conjunction of its
  components' at the matching parts;
- the model of `RefMut<k, T>`, which is the referent's model when the
  reference was made, as for `Ref<k, T>`; the trusted rule *Lend held*
  states it for the `&mut` case too;
- the fields `Lending<T> { value: T }` and `LendingMut<T> { value: T }`,
  and `lend`'s and `lend_mut`'s fact `view.value === self`;
- an associated type's logical arguments are part of its type
  (`gen.assoc`, S7): `S::Inside<{k}>` and `S::Inside<{j}>` are one type
  only when `k` and `j` are the same term;
- the core text that the build relies on. A `gives` entry may be declared
  over an associated type and settles when the type is known
  (`core.check.trait`, `core.entry.held`). An indexed
  associated type of a type parameter is a family over its indices'
  models (`core.check.trait`). The built-in tuple scope is
  `core.check.enter.tuple`.

The build is PR #307 and, for S7, PR #321 on top of it. Together they give
the outcome stated for every example this RFC adds, except where
*Unresolved questions* says otherwise.

## Motivation

Under RFC 0030 a `using` body knew only the types of what it entered.
This program could not prove its `prove!`:

```proverb
fn example() -> u32 {
    let n = 42u32;
    using n.lend() as r {
        let value = r.get();
        prove!(value === n);    // life.shared-model: r's model is n's
        value
    }
}
```

The old statement form `using r = n.lend();` called `begin_shared`, whose
contract gave the fact. A generic `Scope::enter` cannot see that contract.
The owner's principle that every implicit fact can be named settles where
the fact belongs: in the trait, as `entered`, so generic code holds
`S::entered(s, x)` and concrete code holds the unfolded fact.

## Design

### `entered`

`ops.using`, step 3: the block brings the key, the permission and the fact
`enter` gives into scope. Under a bound `S: Scope` the fact is
`S::entered(s, x)` and nothing more
(`litmus/ops-using/entered-is-all-a-generic-scope-knows.reject.prvb`). An
implementation defines `entered` and may restate `enter` with it unfolded
(`gen.trait.contract.restate`). A block over a scope of known type then
holds the unfolded fact, and elaboration calls that implementation's own
`enter`.

### Scopes that need their place exclusively

RFC 0030 has one trait whose `enter` takes `&self`, and `LendingMut`
implemented it. That is unsound. `lend_mut` gives a `LendingMut` place,
and a shared hold of that place does not stop a second one:

```proverb
let mut x = 1u32;
let v = &mut x.lend_mut();
using v as mut a {
    using v as mut b {            // accepted under RFC 0030
        let p = &mut a.deref_mut();
        let q = &mut b.deref_mut();
        p = 1u32;
        q = 2u32;
        prove!(p === 1u32);       // accepted, and false
    }
}
```

An early build of #307 accepted this program. The owner chose a second
trait on 2026-12-22 (S8). `ScopeMut` has `Scope`'s members with
`enter(&mut self)` and `exit(&mut self)`. A `using` block holds the place
of such a scope by `&mut` and enters through that hold, so a second entry
is an ordinary borrow conflict (`ops.using.exclusive`). The core rule is
`core.check.enter.exclusive`: the entered hold is itself held until the
exit, and the place's content is replaced at the entry and at the exit,
so no fact about it survives the block. The entry itself uses the hold as
an argument of the same mode is used (`core.check.enter`), so an earlier
hold of the place that is still in force excludes it.

Inside the block the place cannot be named, in logic either. A generic
block over `S: ScopeMut` therefore holds `S::entered(s, x)` but cannot
write it (`litmus/ops-using/exclusive-names-entered-place.reject.prvb`).

A head of several places enters each by its own trait, so
`using (a.lend_mut(), b.lend()) as (mut x, y)` lends one exclusively and
one shared (`ops.using.head`). All the places are held before the first is
entered (`ops.using.order`). The built-in tuple scope stays a `Scope`
of `Scope`s; no tuple is a `ScopeMut`. Generic code asks for `S: Scope`
or `S: ScopeMut`.

A type may implement both traits. A head written `&mut p` then picks
`ScopeMut` and any other head picks `Scope` (S9, the agent's choice).
`&mut p` always needs a place that may be borrowed by `&mut`.

### `Held<k>`

RFC 0080 renamed the permission struct `Deed` to `Share`. `Scope`'s
associated type is now `Held<k>`, so that it clashes with neither name
(`ops.using.deed`; the rule's identifier is kept). It is
`?Discard + Fungible` (`perm.fungible`), and `Alive<k>` is `Fungible`.

### The model of `RefMut`

`life.shared-model` gains a paragraph. The model of `RefMut<k, T>` is the
referent's model when the reference was made. No rule relates it to the
place after a write through the reference, or after any call that takes
the reference by `&mut`, so it says nothing about the current value. The
value in the place now is read through the reference, and the value when
the borrow ends is `final!(r)` (`life.final`, `life.lend.final`). Freeze
and Split give references whose models no rule states, so a stale
starting model cannot reach a `Ref` that is read. A model that followed
the current value would need every write to update it, which no trusted
rule does.

### Index arguments of an associated type

`gen.assoc` already lets an associated type take logical parameters
(`type Inside<k: Key>`), and the core already keeps their arguments in a
projection's type. The type checker did not: it read
`<S as Scope>::Inside<{k}>` as `<S as Scope>::Inside`. Under a bound
`S: Scope`, a `using` block's pattern then had a type that the core
rejected, and two values entered under different keys had one type
(`litmus/gen-assoc/index-arguments-are-identity.reject.prvb`). The owner
chose (S7) to make the arguments part of the type, as the logical
arguments of a struct are. A block's key is such an argument whatever its
type, `<S as Scope>::Key` included: it is a logical variable of the block
(`ops.using.key`, unchanged).

`std`'s `Scope` declares `type Inside<k: Key>;`, as chapter 6 has it. The
build had marked it `?Discard`, which no implementation needs: a
reference holds no value of its referent's type, so `RefMut<k, T>` is
`Discard` for every `T` (`types.class.discard.param`). Under a bound
`S: Scope`, the pattern of a `using` block may therefore be left unused.

### Core

`core.check.enter.exclusive` is new, for `ScopeMut`. Beyond it and RFC
0030's `core.check.enter.tuple`, no core judgement is added. The core text
states two things that the build relies on:

- an associated permission type in `gives`, as `Self::Held<k>`, settles
  when the type is known, as a `needs` entry already does;
- `type Inside<k: Self::Key>` of a type parameter is a family over its
  indices' model types.

## Rules

| Rule | Examples |
|---|---|
| `gen.assoc` | `litmus/gen-assoc/index-arguments-are-identity.accept.prvb`, `litmus/gen-assoc/index-arguments-are-identity.reject.prvb` |
| `ops.using` | `litmus/ops-using/entered-of-generic-scope.accept.prvb`, `litmus/ops-using/borrowed-heads.accept.prvb`, `litmus/ops-using/entered-is-all-a-generic-scope-knows.reject.prvb`, `litmus/ops-using/exclusive-names-entered-place.reject.prvb` |
| `ops.using.exclusive` | `litmus/ops-using/exclusive-and-shared-head.accept.prvb`, `litmus/ops-using/borrowed-heads.accept.prvb`, `litmus/ops-using/exclusive-again-after-block.accept.prvb`, `litmus/ops-using/exclusive-entered-twice.reject.prvb`, `litmus/ops-using/exclusive-of-shared-place.reject.prvb`, `litmus/ops-using/exclusive-of-shared-borrow.reject.prvb`, `litmus/ops-using/exclusive-names-entered-place.reject.prvb` |
| `ops.using.head` | `litmus/ops-using/exclusive-and-shared-head.accept.prvb`, `litmus/ops-using/shared-same-place.accept.prvb`, `litmus/ops-using/exclusive-same-place.reject.prvb` |
| `core.check.enter.exclusive` | `litmus/ops-using/exclusive-and-shared-head.accept.prvb`, `litmus/ops-using/exclusive-entered-twice.reject.prvb` |
| `gen.scope.tuple` | `litmus/ops-using/tuple-entered.accept.prvb`, `litmus/ops-using/tuple-of-values-is-no-scope.reject.prvb` |
| `life.lend` | `litmus/ops-using/tuple-entered.accept.prvb`, `litmus/life-lend/mut-starting-model.accept.prvb`, `litmus/life-lend/mut-lend-fact-after-block.reject.prvb` |
| `life.rules` | `litmus/life-lend/mut-starting-model.accept.prvb`, `litmus/life-lend/mut-model-after-write.reject.prvb` |
| `life.shared-model` | `litmus/life-lend/mut-starting-model.accept.prvb`, `litmus/life-lend/mut-model-after-write.reject.prvb` |
| `core.check.enter.tuple` | `litmus/ops-using/tuple-entered.accept.prvb` |
| `core.check.trait` | `litmus/ops-using/entered-of-generic-scope.accept.prvb`, `litmus/ops-using/entered-is-all-a-generic-scope-knows.reject.prvb` |
| `core.entry.held` | `litmus/ops-using/entered-of-generic-scope.accept.prvb`, `litmus/ops-using/entered-is-all-a-generic-scope-knows.reject.prvb` |
| `perm.tuple` | `litmus/ops-using/tuple-entered.accept.prvb` |

A type that implements both traits has no example, because a program
cannot implement either trait yet (*Unresolved questions*). A hold of the
entered place that is taken before the entry has no source example, since
`using` holds its place and enters it at once; the core corpus covers both
orders. The source rejects for `core.check.enter.exclusive` fail at the
second hold of the place, and the corpus isolates the rule itself.

`core.check.enter.tuple` and `perm.tuple` have no new reject: a tuple
whose components are not scopes is rejected before the core
(`litmus/ops-using/tuple-of-values-is-no-scope.reject.prvb`, by
`gen.scope.tuple`), and a tuple scope's permission that is moved away is
rejected by `core.check.enter.pinned`, which is unchanged
(`litmus/ops-using/using-deed-ended.reject.prvb` for one scope).

## Reworded rules

RFC 0030's meaning, moved into the chapters, or worded for `Held` and
RFC 0080, or for the `&mut` form of an entry:

| Rule |
|---|
| `ops.using.as` |
| `ops.using.only` |
| `ops.using.key` |
| `ops.using.deed` |
| `ops.using.order` |
| `ops.for.lend` |
| `life.lend.final` |
| `life.lend.several` |
| `core.check.call` |
| `core.check.enter` |
| `core.check.enter.pinned` |
| `core.dyn.steps` |
| `core.syntax.statements` |
| `core.sound.trusted` |
| `elab.hold` |
| `elab.table` |
| `syntax.expr` |
| `syntax.stmt` |
| `fn.closure.move.needs` |
| `gen.impl.no-blanket` |
| `trust.import.roots.give` |

## Removed rules

`ops.using.block` and `ops.using.pattern` were removed by RFC 0030, which
folded them into `ops.using`. `litmus/ops-using/using-semicolon-discard.reject.prvb`
now cites `ops.using`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Scope` gains a logic member, and every implementation defines it. The tuple scope is built in |
| Contracts, logic and proofs | A `using` body holds `entered`. An implementation's restated `enter` is compared after unfolding (`gen.trait.contract.restate`) |
| Ownership and permissions | `Held<k>` is `?Discard + Fungible`. A pinned permission is kept across join points |
| Erasure and runtime behavior | `entered` and `RefMut`'s model erase |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | No new codes |
| Trust model and Lean model | `lend`, `lend_mut`, `begin_shared` and `begin_mutable` stay trusted (`life.rules`); the two `enter` functions call the last two. Their contracts now also give `entered` and `view.value === self`; the rule *Lend held* is widened to state the starting model of the `&mut` case, and `trusted.lifetimes` in `design/TRUST.md` says so. The core rules are modelled in Lean first, in `lean/Proverb/CoreSpec` |

## Alternatives

- An implementation's `enter` could give more than the trait's. Rejected
  by the owner (S2), because an implementation restates the trait's
  contract exactly (`gen.trait.contract`).
- Leave the fact out. Then the RFC 0010 example above would no longer
  prove, so this is a regression from the statement form.
- One `Scope` trait with an associated borrow mode, or exclusive entry only
  for a `lend_mut` call written in the head (S8, options b and c). The first
  needs borrow modes in the language; the second makes lending a special
  case that user scopes cannot have.
- A `Seen<k>` associated type instead of `RefMut`'s model (S3, option b).
  It costs one more associated type on every scope, and `lend_mut` would
  state nothing.

## Prior art

Rust's `Deref` guards and Lean's `bind` give no comparable fact. Verus and
Creusot model a mutable borrow as a pair of the current and the final
value (`*r`, `^r`). Here, the starting model plays the role of `*r` at
creation, and `final!(r)` plays the role of `^r`.

## Unresolved questions

Decisions S4 to S6 and S9 in the issue were the agent's. The owner
accepted the RFC with them as written. The build has these gaps:

- A `using` block over a scope of a type parameter whose `Inside` is left
  abstract fails in elaboration on #307
  (`litmus/ops-using/entered-of-generic-scope.accept.prvb`). The build of
  S7, stacked on #307, checks it.
- The Lean reference type checker represents no logical arguments in its
  types, a struct's included, so it cannot model S7; the Lean/Rust
  comparison of types leaves a projection's index arguments out.
- A key of a type that is not opaque cannot yet be named by `using<k>`.
- A program cannot implement `Scope` or `ScopeMut` itself yet. Naming the
  key as a result of `enter` outside `std` waits for RFC 0077, which is
  still a draft. Until then only `std`'s lending implements them, and S9
  cannot be tested.
- A generic function that enters `S: Scope` or `S: ScopeMut` cannot yet be
  called at a `Lending` or `LendingMut`.
- A model of the scope recorded before an exclusive block
  (`let s0 = model!(s);`) is not supported for a type parameter, so what a
  generic exclusive block knows of the scope cannot be stated yet.
- `?` leaving a `using` block waits for RFC 0002's build (#252).
- The built-in tuple scope reaches generic code (`S: Scope` at a tuple)
  only in the type checker. Elaboration has no evidence for built-in
  implementations yet, and the core corpus has no tuple-scope program.
- `Lent` and reclaim wait for RFC 0061.

## Review

A second fresh review agent read the `ScopeMut` text on 2026-12-22, and ran
its probe programs on the build of #321. It found no way for a source
program to hold two live exclusive references or a stale fact. It found
that the core accepted an exclusive entry while an earlier `&mut` hold of
the place was in force (now excluded by `core.check.enter`, in Lean and in
Rust), a chapter 10 example that the rules reject, rules worded only for a
tuple scope or only for `&`, that `&p` and `&mut p` heads were not built,
that a build entered the first place of a head before holding the second,
and missing gaps and examples. Each is fixed above or listed as a gap. The
text written in answer to it has not been reviewed again.

A fresh review agent read this RFC, its issue and the chapter diff on
2026-12-19. It found a model claim that no contract carried (writes
through a `RefMut`), `Lending`'s missing `value` field and `lend` fact, a
missing `LendingMut` implementation in chapter 10, a stale join-point
paragraph, stale `deed`/`share` wording in chapters 13 and 14, and
examples citing rules they do not test. Each is fixed above. It also
asked for trust text for the `&mut` case of *Lend held*, now in
`life.rules` and `design/TRUST.md`. Not addressed: whether equating an
indexed associated type to a plain type (`Scope<Inside = u32>`) is
specified (`gen.assoc`); the build accepts it.

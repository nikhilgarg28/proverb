# RFC 0123: Closures list everything they use

- **Status:** accepted
- **Issue:** issues/closures-list-what-they-use.md
- **Supersedes:** none

## Summary

A closure lists everything it uses from around it: values, permissions and
facts. Today an entry of the list is a mode and a local. Now it may also be a
mode and a type:

```proverb-loose
using<k> xs.lend() as r { r.iter().all([&Alive<k>] |x| x.get() < 128) }
both([limit, &Abort] |x| { assert!(x < limit); true })
apply([&xs, i, @(i < xs.len())] |x| xs[i])
```

This builds on the capture lists of the draft [RFC 0091](0091-direct-captures.md),
which the owner has [decided](../decisions/direct-captures.md) and which are in
the compiler. It adds no trust. Nothing here is built.

The owner has asked for the complete list and agreed to this form of an entry.
The owner accepted the RFC on 2026-12-25, and on the same day changed one of its
[choices](#choices): a permission listed by type is held, like any borrow.

## Motivation

The usual way to write a search over a slice is refused:

```proverb-loose
fn ascii(xs: &[u8]) -> bool {
    let mut ok = true;
    using xs.lend() as r { ok = r.iter().all(|x| x.get() < 128); }  // P0224
    ok
}
```

`x.get()` needs `&Alive<k>`. The `using` block has it, but under no name, so
the closure has nothing to list. With a name it works today:

```proverb-loose
fn ascii<k: Lifetime>(r: Ref<k, [u8]>) -> bool needs(alive: &Alive<k>) {
    r.iter().all([&alive] |x| x.get() < 128)
}
```

Facts are worse off. No fact from around a closure reaches its body today,
listed or not:

```proverb-loose
if i < 4 { apply([&xs, i] |x| xs[i]) }          // P0312: is `i` in bounds?
fn pick(.., h: @(i < 4)) { apply([&xs, i, h] |x| xs[i]) }          // P0300
```

A closure that is stored is different again. In `filter(|x| { assert!(x < 9);
x > 2 })` the compiler works out from the body that the closure needs `Abort`,
and nothing in the source says so.

## Design

### Entries

| Entry | What it does |
|---|---|
| `x`, `mut x` | copies or moves the local `x`; with `mut` the closure may change its own `x` |
| `&x`, `&mut x` | borrows the local `x` |
| `T`, `&T`, `&mut T` | the same for a value found by its type |
| `@(P)` | proves `P` here, and knows it in the body |

An entry `T` is written and found as an unnamed entry of `needs` is. So `T`
must be `Fungible`: any two values of the type are the same, and it doesn't
matter which is taken. `[u32]` is refused, because it does matter which `u32`.
The rule is the same for a permission, for a user's own token type, and for a
generic `T: Fungible`.

`using<k>` is needed to write `Alive<k>`. A block that says only `using` has
no name for its key.

### `&` means one thing

A borrow in the list is held from where the closure is written for as long as
the closure lives. It doesn't matter whether the entry is `&x` or `&T`:

```proverb-loose
let small = [&Abort] |x: u32| { assert!(x < 4); true };
exclusive();            // needs(&mut Abort): refused, `small` holds it
small(1);
```

The list then shows all that a closure needs. Whoever calls it has to have
nothing.

A closure that holds a borrow can't be stored today, whatever it borrows
(`fn.capture.storage`). So `filter([&Abort] ..)` and `map([r, &Alive<k>] ..)`
are refused until it can. The programs that do this now rely on permissions
that the compiler infers from the body and borrows at each call. That
inference goes away only once closures that hold borrows can be stored, so no
program loses its meaning in between. See [the order](#order).

### A name or a type

Both can be a single name. A local of that name wins, and otherwise it is a
type. So today's lists keep their meaning, and a misspelled local is an error
unless a type has that spelling too. To list by a type that a local hides,
rename the local.

The parser doesn't have to know which it is. It already takes `[..]` for a
capture list by what follows the closing bracket, a complete `|..|` header,
and doesn't look at the entries to decide. I tried an entry that is any type
in the real parser. `[&Alive<k>, @(i < xs.len())] |x| x` is a closure, and
`[a < k, b > (c)] | y` and `[Alive<k>(3)] | y` stay arrays followed by an
operator, as they are today.

### Facts

The body knows a fact only if the closure lists it. `@(P)` is proved once,
where the closure is written, by the search that fills `_` anywhere. So the
list has one entry for each fact that the body needs, and none for the steps
that prove it. A proof with a name is listed by name.

`P` has to hold at every call, for the values that the closure has:

- Each local in `P` has an entry by name, before the fact.
- None of them is `mut x` or `&mut x`. After a first call that changes `i`,
  `i < 4` may be false.
- A copied `n` can't change, whatever happens to the original. A borrowed `&n`
  can't change while the closure holds it.
- A proof `h` may be older than the closure. If `i` has changed since, `h` is
  about the old value and is refused.

The first two hold for a type that mentions a local, too.

What a type says about its values needs no entry: a `u8` is below 256, and a
struct with a proof field brings its proof along.

### What the compiler already does

I ran these on 2026-12-25, with named entries in place of types, on a compiler
that has PRs #472 and #644:

| Case | Today |
|---|---|
| `[&a]` for `needs(a: &Abort)`, `[&mut b]`, `r.iter().all([&a] ..)` | accepted |
| `[&a]` in a closure that is stored | P0211 |
| A borrow held by a `let` closure, and an exclusive use of it in between | P0307 |
| Listed proof, `[n, h]` | P0300 |
| Unlisted fact | P0312 |
| Unlisted permission, function with a closure-typed parameter | P0224 |
| Unlisted permission, `filter` and `let` | accepted, inferred from the body, borrowed at each call |

One accepted rule isn't followed. [fn.contract.find.choice](../../spec/18-proposed-fungible-contracts.md)
says that a call chooses among the *eligible* permissions, those free in the
mode it asks for. The compiler takes the last one of the type even while it is
borrowed, and then reports P0307 although another is free. Entries found by type rely
on this rule, so the RFC adds an example for it.

## Rules

| Rule | Examples |
|---|---|
| `syntax.capture.entry` | `litmus-packages/closure-lists/fact.accept.json`, `litmus-packages/closure-lists/permission-of-a-scope.accept.json` |
| `fn.capture.entry` | `litmus-packages/closure-lists/local-before-type.accept.json`, `litmus-packages/closure-lists/misspelled-name.reject.json`, `litmus-packages/closure-lists/mutable-type.reject.json` |
| `fn.capture.all` | `litmus-packages/closure-lists/fact-unlisted.reject.json`, `litmus-packages/closure-lists/inner-closure.accept.json`, `litmus-packages/closure-lists/inner-closure.reject.json`, `litmus-packages/closure-lists/permission-unlisted.reject.json` |
| `fn.capture.by-type` | `litmus-packages/closure-lists/generic-fungible.accept.json`, `litmus-packages/closure-lists/not-fungible.reject.json`, `litmus-packages/closure-lists/permission-exclusive-in-callee.reject.json`, `litmus-packages/closure-lists/permission-exclusive.accept.json`, `litmus-packages/closure-lists/permission-held-between-calls.reject.json`, `litmus-packages/closure-lists/permission-missing.reject.json`, `litmus-packages/closure-lists/permission-of-a-scope.accept.json`, `litmus-packages/closure-lists/permission-shared-used-exclusively.reject.json`, `litmus-packages/closure-lists/permission-shared-with-callee.accept.json`, `litmus-packages/closure-lists/permission-to-abort.accept.json`, `litmus-packages/closure-lists/stored-exclusive.reject.json` |
| `fn.capture.about` | `litmus-packages/closure-lists/fact-about-changed.reject.json`, `litmus-packages/closure-lists/fact-about-unlisted.reject.json` |
| `fn.capture.fact` | `litmus-packages/closure-lists/fact-about-a-copy.accept.json`, `litmus-packages/closure-lists/fact-by-name.accept.json`, `litmus-packages/closure-lists/fact-unproved.reject.json`, `litmus-packages/closure-lists/fact.accept.json`, `litmus-packages/closure-lists/proof-about-older-value.reject.json` |
| `fn.contract.find.choice` | `litmus-packages/closure-lists/borrowed-value-skipped.accept.json` |

`syntax.capture.entry` has no rejected one, because what it leaves out is an
ordinary parse error. `fn.capture.about` has no accepted one of its own:
`fact.accept.json` is one. `fn.contract.find.choice` doesn't change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Closure types stay as they are. The signature of a function that takes a closure doesn't say what the closure borrows; the caller sees it in the list. |
| Contracts, logic and proofs | Facts enter a closure only through its list. Logic and proof lambdas are unchanged. |
| Ownership and permissions | Every borrow in the list is held from where the closure is written. |
| Erasure and runtime behavior | An entry of a proof or an erased permission has no size. A `Fungible` value with run-time data takes the space it takes when named. |
| Modules, compilation and caching | See [Cost](#cost). |
| C interoperability | None. A closure with an entry still can't become a function pointer. |
| Diagnostics | P0224 and P0312 in a closure's body suggest the entry to add when the scope around the closure has it. No new code. |
| Trust model and Lean model | None. Elaboration writes entries as fields, contract entries and proofs that Core checks. |

### Programs that change

A closure that uses a permission without listing it has to list it. `std` has
no such run-time closure. In the repository I found about 40, by searching for
closures that call `get()` on a handle or assert:

- the iterator tests in `examples/iterators/tests/`, about 30;
- six programs in `compiler/crates/driver/tests/build_commands.rs`;
- `compiler/crates/elab/tests/closure-asserts.prvb`;
- the accepted example `litmus-packages/iterator-combinators/scoped.accept.json`.

Those passed to `map` or `filter` also need closures that hold borrows to be
storable, which is separate work. Most add `&Alive<k>` and write `using<k>` for `using`:

```proverb-loose
using<k> n.lend() as r { (0u32..3u32).map([r, &Alive<k>] |x| x.wrapping_add(r.get())).sum() }
```

`litmus-packages/direct-captures/stable.accept.json` uses a fact it doesn't
list, `k < 1` for `xs[k]`. It isn't built, and it changes if facts are listed.
Accepting this RFC accepts those two changes to accepted examples. The build
makes them.

## Cost

- **Writing it.** A body that reads through a `Ref`, asserts, or indexes with
  an outside bound gets about one more entry, which can be longer than the
  body.
- **Compile time.** Not measured. A fact is proved once per closure. A
  function that takes a closure type is copied today for each closure that
  borrows, and entries such as `&Abort` would make that more common,
  though the copies differ only in things that are erased. The build measures
  this and shares the copies if it matters.

## Alternatives

- **Borrow permissions without listing them.** This RFC's first version. The
  owner wants the list to be complete.
- **`_: T` for an entry without a name, and `x: T` to state a type.** The
  owner preferred the bare type. `x` already has a type where it is declared.
- **`bind!(T)`,** an expression that gives a name to a value found by its type.
  A bare type says the same in the list, where it is needed, without a new
  form. `_` as an expression stays for proofs.
- **Infer facts, list the rest.** Copying a proof limits nothing around the
  closure, while a borrowed permission does. So one could list what can't be
  copied and leave facts out. It is shorter, but a change to the enclosing
  function can then break a closure that shows no link to it.

## Choices

The first of each holds.

1. Facts are listed like everything else, or known without an entry.
2. `&T` is held from where the closure is written, as `&x` is, or borrowed at
   each call by whoever calls the closure. The RFC first had the second,
   because such a closure can be stored. The owner chose the first, so that `&`
   has one meaning. It costs that `map` and `filter` take a closure that reads
   through a `Ref` only once closures that hold borrows can be stored.

A catch-all for shared borrows, `[&]`, is wanted later and has
[an issue](../../issues/capture-everything-shared.md). It would change the
meaning of no program that follows this RFC.

## Prior art

- **C++** lists captures as `[x, &y]`, with `[=]` and `[&]` as catch-alls and
  `[n = expr]` for a new name. A capture has no written type.
- **Rust** captures what the body uses, by the least mode that works. `move`
  changes all of them at once.
- **Mojo and Carbon** also list captures with their modes, and have
  catch-alls. This is from memory and not checked against their documents.
- I know of no language whose capture lists hold permissions or proofs. In
  Dafny and Verus, facts about captured variables come from what the verifier
  knows, and a closure's contract is written on the closure.

## Order

1. The grammar, types as entries, eligibility in the search, and facts. These
   accept more programs and refuse none that is accepted today.
2. Closures that hold borrows can be stored. This is separate work, with its
   own RFC.
3. The list is complete: the inferred `Needs` goes, and the programs above
   change.

The trial on `claude/closure-permissions`, which gave every closure type an
associated `Needs`, isn't used.

## Unresolved questions

None.

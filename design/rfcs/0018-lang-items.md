# RFC 0018: Language items of `std`

- **Status:** proposed
- **Issue:** issues/std-lang-items.md
- **Supersedes:** none

## Summary

Some declarations of `std` are named by the language's rules: the trait
`Scope` that `using` enters, the token rules that are the whole trusted
interface to permissions, the trait `for` iterates through, and the runtime
primitives that `core.check.intrinsic` binds. Today the specification says
which of them it means only in prose. Nothing says how the compiler finds
them, so the compiler recognizes them by their module path and spelling.

This RFC marks them with the data attribute `#[attr(..)]`, which the
closed table of attributes of RFC 0028 (`syntax.attr`, accepted) already
lists, carrying a value of one struct that the specification declares:

```
#[attr(Lang { item: "deed" })]
pub perm Deed<C: ?Discard + Charter>(asset: Asset<C>, stake: C);
```

`Lang`'s field is private to `std`, so only `std` can write a `Lang` value.
That needs no rule of its own: ordinary field visibility
(`mod.vis.fields`) does it. Each `item` is declared exactly once and
checked against the kind and signature the table gives it. A declaration
without a `Lang` value has no meaning of its own, whatever its name or
path. The value is also the "explicit declaration metadata" that
`core.check.intrinsic` already requires for a binding to a runtime
primitive.

Accepting this RFC authorizes:

- the rule `mod.attr.value`: what `#[attr(..)]` holds, and that a value
  other than `Lang` is an error until an RFC gives it a meaning;
- the struct `Lang`, declared by the specification in `std::lang`;
- the rules `mod.std.lang` and `mod.std.lang.check`;
- the table of language items below;
- two revisions: `mod.std.trusted` names its rule by a language item, and
  `core.check.intrinsic` binds a primitive by one.

It no longer depends on the macros RFC: RFC 0028 put `attr` in the
grammar, and the owner decided on 2026-12-09 that this RFC lands now
rather than after the macros RFC. It changes no existing program's
meaning. Nothing in it has been run; the examples are paper examples.

## Motivation

The compiler today gives meaning to names:

- erasure recognizes the lending scope by the prefixes `Lending.enter.`,
  `lend.` and `Ref.deref.` of mangled names
  (`compiler/crates/erase/src/lower.rs`);
- elaboration selects the lifetime primitives' runtime bindings by
  comparing a function's name with `read`, `begin_shared`, `deref` and
  `freeze` (`compiler/crates/elab/src/lib.rs`);
- elaboration finds the Fungible law of a permission implementation by
  `f.name == "same"`;
- elaboration rewrites calls spelled `char::from`, `f32::from_bits` and
  `.to_bits()`, and any `.len()` on an array, slice or `str`, into
  primitive operations, whatever `std` declares for them;
- there are 66 comparisons of the form `is_std_item(id, "perm", "Token")`
  across type checking and elaboration.

None of this is what the specification says. `core.check.intrinsic` says
"an ordinary name such as `alloc` has no intrinsic meaning", and `ops.using`
says the language knows the trait `Scope` "and nothing about what
implements it". The consequences are concrete:

- Renaming a declaration of `std` silently changes what the compiler does.
  The resource-algebra rename (RFC 0017) would have to find every one of
  these strings in the compiler, the Lean model and the exported core
  fixtures.
- A method that happens to be called `len` bypasses its declaration.
- Two different mechanisms, path comparison and name prefixes, stand in for
  one missing rule.

```
// std/perm/perm.prvb: today
pub perm Token<R: ?Discard + Resource>(loc: Loc<R>, value: R);

// with this RFC, and RFC 0017's names
#[attr(Lang { item: "deed" })]
pub perm Deed<C: ?Discard + Charter>(asset: Asset<C>, stake: C);
```

## Design

### The data attribute

RFC 0028 closed the set of attributes (`syntax.attr`) and listed
`#[attr(..)]` in it for this RFC. `mod.attr.value` says what it holds: one
struct literal whose fields are literals, so it is read without evaluating
code, written on any declaration, member, field, variant or parameter.
`Lang` is the one value with a meaning. Any other value is an error
(P0118) rather than ignored, so that a reader never mistakes an inert
value for one that does something. The literal is resolved and checked
for visibility as an ordinary struct literal of the declaration's module,
which is what keeps `Lang` in `std`. A later RFC that gives another value
a meaning adds it to `mod.attr.value`.

### Marking a language item

`std::lang` declares, by the specification as `mod.std.builtin` does:

```
#[derive(Copy)]
pub struct Lang { pub(crate) item: &str }
```

- `mod.std.lang`: a rule that names a declaration of `std` names it by a
  language item: the declaration carries `#[attr(Lang { item: "<name>" })]`,
  and `<name>` is in the table below. The value is written as a struct
  literal, so the compiler reads it without evaluating code. A declaration
  has the meaning a rule gives it only through that value. Its name, module
  path and the names of its members give it none. A language item's own members (a trait's members and associated types, an enum's variants) are found by the names its rule states for them, and are checked with it. A declaration without
  one is ordinary, even when its name or path is that of a language item.
- `mod.std.lang.check`: each name in the table is the `item` of exactly one
  declaration of `std`. That declaration has the kind the table gives, and
  its signature, contract, class bounds and trust are the ones the
  specification states for it. A missing, repeated, unknown or mismatched
  language item is an error in `std` at the declaration. A program is not
  checked against a `std` with such an error.

Outside `std` the struct literal `Lang { item: .. }` names a field that is
not visible (`mod.vis.fields`, P0204), and `std` exports no function or
constant that yields a `Lang`. A user therefore cannot mark a declaration,
and no rule says so separately.

The other attribute values the compiler might one day read, such as a test
marker for a code generator, would follow the same
pattern: a struct the specification declares in `std`, read from `attr`.
This RFC adds only `Lang`.

### The table of language items

The table lists the values of `item`. A row binds when the rule that names
it is accepted; the last column says which RFC that is where the rule is
not yet in the accepted chapters. A language item's members are not rows:
they are found by the names its rule gives them (`mod.std.lang`). Each row
that stands for a family names it by the finite table of its rule, so the
set of items is closed and `mod.std.lang.check` can find a missing one.

| `item` | Kind | Named by |
|---|---|---|
| `charter` | trait | `perm.resource`, `perm.charter` after RFC 0017 |
| `asset` | opaque logical type | `perm.loc`, `perm.asset` after RFC 0017 |
| `deed` | perm | `perm.token`, `perm.deed` after RFC 0017 |
| `deed.create`, `deed.split`, `deed.join`, `deed.validate`, `deed.update`, `deed.validate_two` | trusted step | `perm.rules`, `perm.rules.validate-two.borrowed` |
| `scope` | trait | `ops.using`, `core.check.enter` |
| `iterator`, `consume` | trait | `ops.for.iter`, `ops.for.consume` |
| `drop` | trait | `elab.table` |
| `clone` | trait | `gen.std` |
| `partial_eq`, `partial_ord` | trait | `gen.std`; `ops.trait.compare` (RFC 0037) |
| `option`, `result` | enum | `ops.try`, `gen.std.equality` |
| `try`, `control_flow` | trait, enum | `ops.try.trait` (RFC 0002) |
| `assurance` | trait | `ops.assurance` (RFC 0003) |
| `proved`, `asserted` | struct | `ops.assurance` (RFC 0003); `ops.trait.forms` (RFC 0037) |
| `add`, `sub`, `mul`, `div`, `rem`, `shl`, `shr`, `bitand`, `bitor`, `bitxor`, `neg`, `not` | trait | `ops.trait` (RFC 0037) |
| `index`, `index_mut` | trait | `ops.index`; `ops.index.trait` (RFC 0037) |
| `deref`, `deref_mut` | trait | `ops.deref` |
| `assert` | function | `ops.assert` |
| `unreachable` | function | `logic.unreachable` |
| `mem.<name>`, one for each memory primitive in the table of `mem.trusted` | trusted function | `mem.trusted` |
| `life.<name>`, one for each rule in the table of `life.rules` | trusted function | `life.rules` |
| `intrinsic.<op>.<mode>.<type>`, one for each entry of the core's table of primitives under `core.check.intrinsic` that `std` exposes, such as `intrinsic.add.wrapping.u32` and `intrinsic.add.overflowing.u32` | function with no body | `core.check.intrinsic` |

`Copy`, `Discard` and `Logical` get no row, and neither does `Abort`,
which the core knows as a built-in type (RFC 0003, `ops.abort.authority`).
The declarations of `mod.std.builtin` are declared by the specification, not
by `std` source, and need no attribute.

`Lifetime`, `Alive`, `Dead`, `Ref` and `RefMut` get no row. They are
ordinary declarations of `std::lifetime`, and the core knows nothing about
them (`core.syntax.none`, `trusted.lifetimes`). The lifetime rules are lang
items only as trusted functions, like any other trusted rule.

### What a language item is not

A language item adds no trust. A trusted declaration still needs its entry
in [TRUST.md](../TRUST.md); the value only says which entry it is. A
language item is checked like every other declaration of `std`
(`mod.check`). The value names a declaration; it does not give it a body.


## Rules

| Rule | Examples |
|---|---|
| `mod.attr.value` | `litmus/mod-std-lang/unknown-attr-value.reject.prvb` |
| `mod.std.lang` | `litmus/mod-std-lang/name-alone-is-ordinary.accept.prvb`, `litmus/mod-std-lang/lang-outside-std.reject.prvb` |
| `mod.std.lang.check` | `litmus/mod-std-lang/std-items-are-found.accept.prvb`, `litmus/mod-std-lang/attr-on-member.accept.prvb` |

`mod.attr.value` has no accepted litmus example: the one value it gives a
meaning, `Lang`, is written only in `std`, which a litmus program cannot
replace. `std` itself is its accepted example, checked by the build.
`std-items-are-found.accept.prvb` and `attr-on-member.accept.prvb` are
regression examples: they pass only when `std` declares the items they
use, but they cannot fail on the rule's text alone.

`litmus/mod-std-lang/lang-outside-std.reject.prvb` cites both
`mod.std.lang` and `mod.vis.fields`. The rejection comes from the second,
through the field visibility the first chooses for `Lang`. If that field
were public, the program would be accepted, and its mark would mean
nothing.

`mod.std.lang.check` has no rejected example. A litmus program cannot
replace `std`, and a package case cannot name a package `std` (`mod.std`).
The build adds compiler tests for each error in a modified `std`. The
warning `cargo xtask check` gives for the missing side is expected.

The revisions of `mod.std.trusted` and `core.check.intrinsic` (chapter 23)
change how `std` writes its trusted and primitive declarations. Neither
changes a decided example.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Lang` is one more declaration of `mod.std.builtin`. Traits named in the table keep their rules |
| Contracts, logic and proofs | None |
| Ownership and permissions | The token rules are found by language item. RFC 0017's names are used here; if 0017 is not accepted, only the strings change |
| Erasure and runtime behavior | Erasure and backends identify primitives by the bound declaration, as `core.check.intrinsic` already requires |
| Modules, compilation and caching | `std`'s table of language items is read once per `std`, after name resolution and before type checking, and cached with its signatures |
| Macros (draft, PR #61) | No longer a dependency. The macros RFC, if accepted, adds its own `attr` values to `mod.attr.value` |
| C interoperability | None |
| Diagnostics | Planned codes P0117 (invalid language item in `std`) and P0118 (a data attribute whose value has no meaning). Marking outside `std` reports the existing P0204 |
| Trust model and Lean model | `mod.std.trusted` names trusted rules by language item. The Lean model's references identify the same declarations by item, not by string constants such as `"Token"` |

## Alternatives

For the mark itself:

- **`#[attr(Lang { item: "deed" })]` (recommended).** It uses the
  data attribute RFC 0028 already lists and adds no attribute name. Ordinary
  visibility keeps it inside `std`. It is the same shape any later
  compiler-read marker would take.
- **`#[lang = "deed"]` as its own row, reserved to `std`.** It is shorter,
  but it adds an attribute name, needs a rule of its own to keep it out of
  user code, and is a second mechanism next to `attr`.
- **A general marker, `#[mark(lang = "deed")]`.** It has the same costs as
  the previous option, with one more level of nesting.

For identifying the declarations:

- **Keep matching by path.** This is cheap now, but every rename of `std`
  is a compiler change, and nothing stops a later stage from matching on
  spelling again, as erasure does today.
- **A fixed table of paths in the compiler.** This is better than spellings
  scattered across files, but the table and `std` can still disagree
  silently, and nothing checks the declaration against its rule.

## Prior art

Rust's `#[lang = "..."]` items connect the compiler to `core` the same way,
with a dedicated attribute, and allow lang items outside `core` in
`no_core` crates. Rust does not check them against a written
specification. Here the mark is ordinary typed data, its type is private to
`std`, and the table is part of the specification.

## Unresolved questions

The questions are in [std-lang-items](../../issues/std-lang-items.md):

- L1: `item` names in RFC 0017's vocabulary (`charter`, `asset`, `deed`);
- L2: the rows for the operator traits, which bind only when RFC 0037 is
  accepted;
- L3: the naming of primitive bindings, `intrinsic.<op>.<mode>.<type>`;
- L4: a data attribute value other than `Lang` is an error (P0118) rather
  than ignored.

Settled by the owner on 2026-12-08: the field is named `item`, and `attr`
may be written on every declaration and member. On 2026-12-09 the owner
decided that this RFC lands now, on RFC 0028's `attr`, not after the
macros RFC.

Implementation sequence after acceptance:

1. Declare `Lang`, mark `std`, add the check after name resolution, and
   give the Lean reference the same table.
2. Replace each path or spelling comparison in the compiler with a lookup in
   the table, one stage at a time, keeping all tests green.
3. Remove the elaboration rewrites of `len`, `char::from` and
   `from_bits`/`to_bits` in favour of `std` declarations bound under
   `core.check.intrinsic`.
4. Add a check that fails if a `std` path or a mangled-name prefix appears in
   a comparison under `compiler/crates`. An `xtask` lint is enough.

The broader return of the compiler and the model to chapter 13 is tracked
separately in [core-conformance](../../issues/core-conformance.md). It
needs no new rules.

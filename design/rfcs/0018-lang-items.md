# RFC 0018: Language items of `std`, and a closed set of attributes

- **Status:** draft
- **Issue:** issues/std-lang-items.md
- **Supersedes:** none

## Summary

Some declarations of `std` are named by the language's rules: the trait
`Scope` that `using` enters, the token rules that are the whole trusted
interface to permissions, the trait `for` iterates through, and the runtime
primitives that `core.check.intrinsic` binds. Today the specification says
which of them it means only in prose. Nothing says how the compiler finds
them, so the compiler recognizes them by their module path and spelling.

This RFC marks them with the data attribute of the macros RFC
(`macro.attr`, draft in PR #61), carrying a value of one struct that the
specification declares:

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

The RFC also closes the grammar of attributes. Only the attribute names in
one table of the specification may be written, each with its own argument
grammar and places. A user's macro appears only inside one of them, as in
`#[derive(Trait)]` or `#[wrap(decorator(..))]`. Typed data goes in
`#[attr(..)]`, never in a new attribute name.

Accepting this RFC authorizes:

- the closed table of attributes and the rule `mod.attr.closed`;
- the struct `Lang`, declared by the specification in `std::lang`;
- the rules `mod.std.lang` and `mod.std.lang.check`;
- the table of language items below;
- two revisions: `macro.attr` may be written on every declaration and
  member, and a `Lang` value is the one attribute value the compiler reads;
  `mod.std.trusted` says a trusted declaration of `std` names its rule by a
  language item.

It depends on the macros RFC for `attr` and the class `Literal`. If that
RFC is not accepted first, this one adds `attr` with only the parts it uses
(see Unresolved questions). It changes no existing program's meaning.
Nothing in it has been run; the examples are paper examples.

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

## Design

### A closed set of attributes

The specification already uses `derive`, `model`, `decreases`, `path`,
`cfg`, `cfg_attr`, `test` and `ignore`, each defined by its own rule. The
draft macros RFC adds `attr` (`macro.attr`). It also adds `#[name(args)]` for
any attribute macro (`macro.use.attribute`), which would make the set open.
This RFC keeps it closed.

| Attribute | Arguments | Written on | Defined by |
|---|---|---|---|
| `derive` | classes and traits, a user's derive macro by its trait | type declarations | `types.class.derive`, `gen.derive` |
| `model` | `derive(..)` of model traits | type declarations | `gen.derive.model.relations` |
| `decreases` | one expression | logic functions | `logic.fn.total` |
| `path` | a string | `mod` | `mod.path` |
| `cfg`, `cfg_attr` | a predicate, and for `cfg_attr` attributes from this table | items, fields, variants | `cfg.predicate`, `cfg.helpers` |
| `test`, `ignore` | none, or a reason | functions | `test.declaration`, `test.selection` |
| `attr` | one constant of a `Literal` type | every declaration, member, field, variant, parameter and static | `macro.attr`, revised here |
| `wrap` | uses of attribute macros, applied in order | items | the macros RFC, which would write `#[wrap(m(args))]` where it now writes `#[m(args)]` |

`mod.attr.closed`: an attribute's name is one of those in the table, and its
arguments and places follow its row. Any other name is an error. A macro is
used as an attribute only inside `derive` or `wrap`.

A new attribute name is a new row, added by an accepted RFC. Macros extend
what appears inside `derive` and `wrap`, and libraries extend what appears
inside `attr`, without growing the table.

### Marking a language item

`std::lang` declares, by the specification as `mod.std.builtin` does:

```
#[derive(Literal, Copy)]
pub struct Lang { pub(pkg) item: str }
```

- `mod.std.lang`: a rule that names a declaration of `std` names it by a
  language item: the declaration carries `#[attr(Lang { item: "<name>" })]`,
  and `<name>` is in the table below. The value is written as a struct
  literal, so the compiler reads it without evaluating code. A declaration
  has the meaning a rule gives it only through that value. Its name, module
  path and the names of its members give it none. A declaration without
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
marker (the macros RFC sketches `Test { should_fail }`), would follow the same
pattern: a struct the specification declares in `std`, read from `attr`.
This RFC adds only `Lang`.

### The table of language items

The table lists the values of `item`. It lists only declarations that an accepted rule already names. A
proposed RFC that names another declaration adds its row, and the row binds
only when that RFC is accepted.

| `item` | Kind | Named by |
|---|---|---|
| `charter` | trait | `perm.resource` |
| `asset` | struct | `perm.loc` |
| `deed` | perm | `perm.token` |
| `deed.create`, `deed.split`, `deed.join`, `deed.validate`, `deed.update`, `deed.validate_two` | trusted step | `perm.rules`, `perm.rules.validate-two.borrowed` |
| `scope` | trait | `ops.using`, `core.check.enter` |
| `iterator`, `consume` | trait | `ops.for.iter`, `ops.for.consume` |
| `drop` | trait | `elab.table` |
| `assert` | function | `ops.assert` |
| `unreachable` | function | `logic.unreachable` |
| each memory primitive of `mem.trusted` | trusted function | `mem.trusted` |
| each rule of `life.rules` | trusted function | `life.rules` |
| each runtime primitive bound under `core.check.intrinsic` | trusted function | `core.check.intrinsic` |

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
| `mod.attr.closed` | `litmus/mod-attr/known-attribute.accept.prvb`, `litmus/mod-attr/unknown-attribute.reject.prvb` |
| `mod.std.lang` | `litmus/mod-std-lang/name-alone-is-ordinary.accept.prvb`, `litmus/mod-std-lang/lang-outside-std.reject.prvb` |
| `mod.std.lang.check` | `litmus/mod-std-lang/std-items-are-found.accept.prvb` |

`litmus/mod-std-lang/lang-outside-std.reject.prvb` cites both
`mod.std.lang` and `mod.vis.fields`. The rejection comes from the second,
through the field visibility the first chooses for `Lang`. If that field
were public, the program would be accepted, and its mark would mean
nothing.

`mod.std.lang.check` has no rejected example. A litmus program cannot
replace `std`, and a package case cannot name a package `std` (`mod.std`).
The build adds compiler tests for each error in a modified `std`. The
warning `cargo xtask check` gives for the missing side is expected.

The revisions of `macro.attr` and `mod.std.trusted` (chapter 23) change
where `attr` may be written and how `std` writes its trusted declarations.
Neither changes a decided example.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Lang` is one more declaration of `mod.std.builtin`. Traits named in the table keep their rules |
| Contracts, logic and proofs | None |
| Ownership and permissions | The token rules are found by language item. RFC 0017's names are used here; if 0017 is not accepted, only the strings change |
| Erasure and runtime behavior | Erasure and backends identify primitives by the bound declaration, as `core.check.intrinsic` already requires |
| Modules, compilation and caching | `std`'s table of language items is read once per `std`, after name resolution and before type checking, and cached with its signatures |
| Macros (draft, PR #61) | Needs `attr` and `Literal`. `macro.attr` gains every declaration and member as a place. `macro.use.attribute` would read `#[wrap(m(args))]` instead of `#[m(args)]` |
| C interoperability | None |
| Diagnostics | Planned codes P0117 (invalid language item in `std`) and P0118 (an attribute not in the table). Marking outside `std` reports the existing P0204 |
| Trust model and Lean model | `mod.std.trusted` names trusted rules by language item. The Lean model's references identify the same declarations by item, not by string constants such as `"Token"` |

## Alternatives

For the mark itself:

- **`#[attr(Lang { item: "deed" })]` (recommended).** It reuses the
  macros RFC's typed data attribute and adds no attribute name. Ordinary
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

- `item` names in RFC 0017's vocabulary;
- whether the operator traits are added now;
- the order relative to the macros RFC. The recommendation is that this
  RFC lands after it. If it must land first, it adds `attr` limited to
  `Literal` struct literals, which the macros RFC then generalizes.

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

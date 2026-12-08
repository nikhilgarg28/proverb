# RFC 0018: Built-in attributes and language items of `std`

- **Status:** draft
- **Issue:** issues/std-lang-items.md
- **Supersedes:** none

## Summary

Some declarations of `std` are named by the language's rules: the trait
`Scope` that `using` enters, the token rules that are the whole trusted
interface to permissions, the trait `for` iterates through, and the runtime
primitives that `core.check.intrinsic` binds. Today the specification says
which of them it means only in prose. Nothing says how the compiler finds
them, so the compiler recognises them by their module path and spelling.

This RFC makes the connection explicit. Such a declaration carries
`#[lang = "<name>"]`, with a name taken from one table. Each name is declared
exactly once, only in `std`, and checked against the kind and signature
the table gives it. Nothing outside the table has a meaning of its own,
whatever its name or path. The attribute is also the "explicit declaration
metadata" that `core.check.intrinsic` already requires for a binding to a
runtime primitive.

The RFC also closes the grammar of attributes. Only the attribute names in
one table of the specification may be written, and each has its own
argument grammar and its own places. A user's macro appears only inside one
of them, as in `#[derive(Trait)]` or `#[wrap(decorator(..))]`, never as an
attribute of its own. `lang` is one entry, and only `std` may write it.

Accepting this RFC authorizes:

- the closed table of attributes and the rules `mod.attr.closed` and
  `mod.attr.std`;
- the attribute `#[lang = "<name>"]`;
- the rules `mod.std.lang`, `mod.std.lang.check` and `mod.std.lang.outside`;
- the lang-item table below;
- a change to `mod.std.trusted`: a trusted declaration of `std` names its
  rule by a lang item.

It changes no existing program's meaning. Nothing in it has been run. The
examples are paper examples.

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
#[lang = "deed"]
pub perm Deed<C: ?Discard + Charter>(asset: Asset<C>, stake: C);
```

## Design

### A closed set of attributes

The specification already uses `derive`, `model`, `decreases`, `path`,
`cfg`, `cfg_attr`, `test` and `ignore`, each defined by its own rule. The
draft macros RFC (PR #61, `macro.use.attribute`) would add `#[name(args)]`
for any attribute macro, which makes the set open. This RFC keeps it closed.

| Attribute | Arguments | Written on | Who may write it | Defined by |
|---|---|---|---|---|
| `derive` | classes and traits, a user's derive macro by its trait | type declarations | any package | `types.class.derive`, `gen.derive` |
| `model` | `derive(..)` of model traits | type declarations | any package | `gen.derive.model.relations` |
| `decreases` | one expression | logic functions | any package | `logic.fn.total` |
| `path` | a string | `mod` | any package | `mod.path` |
| `cfg`, `cfg_attr` | a predicate, and for `cfg_attr` attributes from this table | items, fields, variants | any package | `cfg.predicate`, `cfg.helpers` |
| `test`, `ignore` | none, or a reason | functions | any package | `test.declaration`, `test.selection` |
| `wrap` | uses of attribute macros, applied in order | items | any package | reserved for the macros RFC; binds only when it is accepted |
| `lang` | a string from the lang-item table | items and members | `std` only | this RFC |

- `mod.attr.closed`: an attribute's name is one of those in the table, and
  its arguments, places and package follow its row. Any other name is an
  error. In particular, a macro is used as an attribute only inside `wrap`
  or `derive`, never under its own name.
- `mod.attr.std`: an attribute that the table reserves to `std` is an error
  in any other package.

A new attribute is a new row, added by an accepted RFC. Macros extend what
appears inside `derive` and `wrap` without growing the table. Under this
RFC the macros RFC's `#[name(args)]` becomes `#[wrap(name(args))]`; that
change to its draft is listed under Interactions.

### The `lang` attribute

`#[lang = "<name>"]` is an attribute on an item declaration or on a member
of an `impl` or `trait` block. Its argument is a string literal. A
declaration has at most one.

```
#[lang = "scope"]
pub trait Scope { .. }

impl<C: ?Discard + Charter, prior: Asset<C>, old: C> Deed<C>(prior, old) {
    #[lang = "deed.split"]
    pub trusted "Split is a token rule (perm.rules)"
    fn split(a: C, b: C, deed: Deed<C>(prior, C::join(a, b)))
        -> (left: Deed<C>(prior, a), right: Deed<C>(prior, b));
}
```

### The rules

- `mod.std.lang`: a rule that names a declaration of `std` names it by its
  lang item. A declaration has the meaning a rule gives it only through the
  attribute. Its name, module path and the names of its members confer
  none. An unmarked declaration is ordinary, even when its name or path is
  that of a lang item.
- `mod.std.lang.check`: each name in the table is declared exactly once in
  `std`. That declaration has the kind the table gives, and its signature,
  contract, class bounds and trust are the ones the specification states
  for it. A missing, repeated, unknown or mismatched lang item is an error
  in `std`, reported at the declaration. A program is not checked against
  a `std` with such an error.
- `mod.std.lang.outside`: `#[lang]` outside `std` is an error. This is the
  instance of `mod.attr.std` for `lang`.

### The table

The table lists only declarations that an accepted rule already names. A
proposed RFC that names another declaration adds its row, and the row binds
only when that RFC is accepted.

| Name | Kind | Named by |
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

### What a lang item is not

A lang item adds no trust. A trusted declaration still needs its entry in
[TRUST.md](../TRUST.md). The attribute only says which entry it is. A lang
item is checked like every other declaration of `std` (`mod.check`). The
attribute names a declaration. It does not give it a body.

## Rules

| Rule | Examples |
|---|---|
| `mod.attr.closed` | `litmus/mod-attr/known-attribute.accept.prvb`, `litmus/mod-attr/unknown-attribute.reject.prvb` |
| `mod.attr.std` | `litmus/mod-std-lang/lang-outside-std.reject.prvb` |
| `mod.std.lang` | `litmus/mod-std-lang/name-alone-is-ordinary.accept.prvb` |
| `mod.std.lang.check` | `litmus/mod-std-lang/std-items-are-found.accept.prvb` |
| `mod.std.lang.outside` | `litmus/mod-std-lang/lang-outside-std.reject.prvb` |

Three rules have examples on one side only, and `cargo xtask check` warns
about them as expected:

- `mod.std.lang.check` has no rejected example. A litmus program cannot
  replace `std`, and a package case cannot name a package `std`
  (`mod.std`). The build adds compiler tests for each error in a modified
  `std`.
- `mod.attr.std` and `mod.std.lang.outside` have no accepted example. Their
  accepted side is the shipped `std`, which writes `lang`.
- `mod.std.lang` has no rejected example. It gives no program an error. It
  denies meaning to spellings, which only an accepted example can show.

The revision of `mod.std.trusted` (chapter 23) changes only how `std`
writes its trusted declarations. Its existing example,
`litmus/mod-std/body-to-come-outside-std.reject.prvb`, is unchanged.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Traits named here keep their rules |
| Contracts, logic and proofs | None |
| Ownership and permissions | The token rules are found by attribute. RFC 0017's names are used here; if 0017 is not accepted, only the strings change |
| Erasure and runtime behavior | Erasure and backends identify primitives by the bound declaration, as `core.check.intrinsic` already requires |
| Modules, compilation and caching | `std`'s lang table is resolved once per `std` and cached with its signatures |
| C interoperability | None |
| Macros (draft, PR #61) | `macro.use.attribute` would read `#[wrap(m(args))]` instead of `#[m(args)]`. `macro.derive` and `macro.attr` are unchanged in substance. `attr` would need its own row in the table if that RFC keeps it |
| Diagnostics | Planned codes P0116 (an attribute reserved to `std`, written outside it), P0117 (invalid lang item in `std`) and P0118 (an attribute not in the table) |
| Trust model and Lean model | `mod.std.trusted` names trusted rules by lang item. The Lean model's references identify the same declarations by lang name, not by string constants such as `"Token"` |

## Alternatives

For the attribute that marks language items:

- **`#[lang = "deed"]` as one std-only row (recommended).** It is the
  smallest form, and the table records that it is reserved to `std`.
- **A general marker, `#[mark(lang = "deed")]`, reserved to `std`.** It
  leaves room for other compiler markers under one name. It adds a level of
  nesting with one member, and a future marker can as easily be a new row.
- **An open set of attributes, with `lang` reserved by name.** This is what
  the macros draft implies. It gives up the closed grammar the owner asked
  for.

For identifying the declarations:

- **Keep matching by path.** This is cheap now, but every rename of `std` is
  a compiler change, and nothing stops a later stage from matching on
  spelling again, as erasure does today.
- **A fixed table of paths in the compiler.** This is better than spellings
  scattered across files, but the table and `std` can still disagree
  silently, and nothing checks the declaration against its rule.
- **Separate attributes for rule items and for intrinsic bindings.** Both
  answer the same question: which declaration does a rule mean? One
  attribute keeps a single table and a single check.

## Prior art

Rust's `#[lang = "..."]` items connect the compiler to `core` the same way.
Rust does not check a lang item's signature against a written
specification, and it allows lang items outside `core` in `no_core` crates.
Here the table is part of the specification, and only `std` may declare
lang items.

## Unresolved questions

The questions are in [std-lang-items](../../issues/std-lang-items.md):

- one attribute for both kinds;
- the names, including RFC 0017's vocabulary;
- whether the operator traits are added now.

Implementation sequence after acceptance:

1. Mark `std`, add the check in type checking, and give the Lean reference
   the same table.
2. Replace each path or spelling comparison in the compiler with a lookup in
   the table, one stage at a time, keeping all tests green.
3. Remove the elaboration rewrites of `len`, `char::from` and
   `from_bits`/`to_bits` in favour of `std` declarations bound under
   `core.check.intrinsic`.
4. Add a test that fails if a lowercase std path or a mangled-name prefix
   appears in a comparison under `compiler/crates`. An `xtask` lint is
   enough.

The broader return of the compiler and the model to chapter 13 is tracked
separately in [core-conformance](../../issues/core-conformance.md). It
needs no new rules.

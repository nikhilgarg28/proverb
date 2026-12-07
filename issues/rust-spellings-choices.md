# Choices for Rust's spellings

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0004 on 2026-12-02, with every choice as recommended and S7 as the log says
- **Blocks:** the three changes of RFC 0004, tracked as `derive-for-classes`, `rename-import-to-use` and `rename-interface-to-trait`
- **Rules:** `gen.trait`, `mod.use`, `mod.use.c`, `mod.use.reserved`, `types.class.derive`, `types.class.derive.compiler`

## Question

RFC 0004 (`design/rfcs/0004-rust-spellings.md`) renames `interface` to
`trait` and `import` to `use`, and writes classes in `#[derive(..)]`. The
owner has decided all three, that they are one RFC, that the compiler
derives the marker classes, that the C import is written with `use` for
now, and that rule ids are renamed now. These are left.

| # | Question | Options | Recommended |
|---|---|---|---|
| S1 | How is `!Discard` written? | `#[derive(!Discard)]`, which the parser already accepts. Or an attribute of its own, as `#[linear]`. Or a negative implementation, `impl !Discard for T { }` | `#[derive(!Discard)]` |
| S2 | Which classes does the compiler derive itself? | `Copy`, `Logical` and `!Discard`, all three; none has a member to implement. Or `Logical` and `!Discard` only, with `Copy` derived through the shape by a library `derive impl` | All three |
| S3 | Are `import` and `export` reserved now, for their later use with code that is not Proverb? | Yes. `import` is reserved today and `export` is not. Or no, and the later RFC reserves them | Yes |
| S4 | What becomes of the word `interface`? | It stays reserved, and a declaration that uses it gets an error that names `trait`, as `trait` does today. Or it becomes an ordinary name | Stays reserved |
| S5 | Do the eleven `trust.import` rule ids change? | No: they are about importing C declarations, and the word is meant to return. Or they become `trust.use` | No |
| S6 | Rule ids are described as permanent (`AGENTS.md`). What is the rule after this? | An RFC may rename ids until the first alpha, listing each old id beside its new one; from then they are permanent. Or this RFC is a single exception | The first |
| S7 | When does it land? The change touches about 135 files of the specification, library and examples, and every open pull request. | After the open design pull requests, each of which is then untouched. Or first, with each open pull request rebased over it | After |
| S8 | A rejection of an old spelling stops parsing once the parser rejects it, and every fixture must parse. How does a fixture say it expects a syntax error? | A field of the fixture, which the repository check then requires to hold: the source does not parse and the first diagnostic matches. Or the cases move to the parser's own tests under `compiler/crates/syntax/tests/ui`, which are given rule ids | A field of the fixture |

## Least committal choice

None was needed: the owner decided each.

## Log

### 2026-12-02, RFC 0004 drafted

Raised with the RFC at the owner's request. The owner's decisions and
answers are in the logs of [derive-for-classes](derive-for-classes.md),
[rename-import-to-use](rename-import-to-use.md) and
[rename-interface-to-trait](rename-interface-to-trait.md).

The parser was tried on each spelling. `#[derive(Copy)]`,
`#[derive(Logical)]` and `#[derive(!Discard)]` parse today. `trait` and
`use` are rejected with an error that names Proverb's word, so no example
in the new spelling can be a checked fixture yet; the RFC's examples for
those two are rejections written in the old spelling.

### 2026-12-02, review of pull request 48

A review on the owner's account asked for four corrections, and all four
were made.

- The build plan named only the parser. A class is read from a
  declaration's bounds by name resolution and type checking, in Rust and
  in their Lean references, and the plan now says where it is read from
  instead and what must be shown unchanged. Six examples were added for
  the three behaviours that fail if a class is not read.
- The rejections of old spellings cannot stay fixtures once the parser
  rejects them. [syntax-reject-fixtures](syntax-reject-fixtures.md) is the
  task, the order of work puts it first, and S8 is the choice of form.
- The accepted example derived `PartialEq` without the relation on its
  model that the trait requires. It now derives `Model` and `Clone`,
  which need none.
- The rejection of `import` named a module that does not exist. It now
  has its own module in the fixture, so that only the keyword is wrong.

### 2026-12-02, accepted

The owner accepted RFC 0004. S1 to S6 and S8 are decided as recommended.
On S7 the owner decided that the rewrite and the implementation land
together, later, and allowed an exception to the separation of design and
build changes at that landing. The owner also confirmed that `Clone` in
the accepted example is in order: its law is stated with `===`, which
every model has, and needs no relation on the model.

Nothing is rewritten or implemented by the acceptance. The accepted rules
are in a chapter of their own until the rewrite.

### 2026-12-04, `derive impl` retired

RFC 0016 retires the `derive impl` form this issue mentions: a derive macro, made a trait's by `derive X using m;`, does what it did. The parser now reports `derive impl` (P0017) with the derive macro to write; the macro build (`issues/macros-build.md`) has the details. The text above is history and is not rewritten.

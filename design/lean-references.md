# Lean references for the front end

- **Status:** accepted

Each stage of the compiler after parsing has a second implementation in
Lean, written from the specification: name resolution, type checking and
elaboration, as the core checker already has. Each stage is compared with
its reference on its own input, in continuous integration, on the litmus
programs, the compiler's test cases and generated programs. Parsing is
checked by property tests instead. Erasure and code generation are left
for later.

## The problem

The front end is not trusted ([TRUST.md](TRUST.md)): the core checker
examines whatever it produces, so a mistake in it cannot make an unsafe
program accepted. It can make a program that is accepted and means
something else. Here an elaborator that read `a > b` as `a < b` writes a
core program that returns the smaller number:

```
fn max(a: u32, b: u32) -> u32 {
    if a > b { a } else { b }
}
```

The core program checks: nothing in it says which number it should
return. The program built is not the program written, and no stage
notices. The same happens when a name resolves to the wrong declaration of
the same type, when a number is given the wrong integer type and so
overflows at another bound, when a method call is bound to the wrong
function, or when a contract is translated into a weaker one. Tests catch
the mistakes someone thought to test for.

Most compilers rely on tests, and on random programs compiled by several
compilers and compared. A few have been proved correct in a proof
assistant, each at the cost of many person-years, with performance and
diagnostics second.

## Options

1. **Tests alone**: the litmus programs, the test cases, each rule
   weakened in turn. Cheap, and they miss what nobody wrote a test for.
2. **Checkers in Lean** that confirm each stage's output against the
   rules, node by node, without computing it: a quarter of the code of a
   second implementation. A checker sees nothing when a valid program is
   wrongly rejected, and cannot fully confirm a choice that a rule makes
   only when nothing else constrains it, such as a number that defaults to
   `i32`.
3. **A second implementation of each stage in Lean**, compared with the
   compiler's. It sees both directions, a program wrongly accepted and one
   wrongly rejected, and every choice. It is the most code of the three
   that keep the compiler in Rust.
4. **The compiler written in Lean**, and proved. One implementation, so
   nothing to compare it with until the proofs exist; the proofs are the
   large cost; and the compile-time goals of [performance](performance.md)
   are harder to meet without control of memory layout and threads.
5. **The Rust code translated into Lean and proved.** The code must stay
   inside the subset the translation handles, which excludes threads and
   most of the standard library the compiler uses, and each stage still
   needs a specification and a proof against it.

Option 3 is taken.

## References for each stage

| Stage | Reference | Compared |
|---|---|---|
| Parse | A Lean lexer and reader of the grammar chapter (`lean/Reference/Parse`) | The tokens and lexical errors; for a text the compiler accepts, the tree, every node and token; for a text it rejects, that the reference's first error is one of the compiler's, code and place |
| Resolve | A Lean resolver | The verdict, and the code of each error; for each use of a name, the declaration it refers to |
| Type-check | A Lean type checker | The verdict, and the code of each error; the type of each expression and local; the function each call means; the mode of each argument; which numbers took their type by default |
| Elaborate | A Lean elaborator | The verdict, and the code of each error; each contract and proposition exactly; each function body by behaviour |
| Check core | The Lean model's checker | As now ([the compiler](compiler.md)) |
| Erase, generate | Later | The compiled program against the Lean interpreter, as now planned |

**Each stage on its own input.** The compiler writes the output of each
stage, and each reference reads the compiler's output of the stage before
it, not its own. A mistake upstream is then found at its own stage and
does not hide one downstream. The parse tree, the resolved tree, the typed
tree and the core are each written in one format from one schema, as the
core already is.

**Bodies by behaviour, first.** Elaboration makes choices the
specification does not fix: names of temporaries, where a place is closed,
the order of `end`. Comparing core programs exactly would make the
reference copy each of them. Until chapter 14 fixes them, two core
programs are compared by running both in the Lean interpreter on the same
arguments and requiring the same results and the same aborts. Contracts
and propositions are compared exactly from the start: chapter 14 states
the term for each form of proposition, so that both elaborators write the
same one.

**Coverage.** A reference covers at least what its Rust stage covers. A
construct one of them covers and the other does not yet is reported, not
compared, and the count is printed.

**The programs compared.** The litmus programs, the compiler's test cases,
the examples of the diagnostic pages, and generated programs, built up in
steps:

1. Litmus programs mutated: cut, reordered, a deed changed.
2. Well-typed programs of the first slice: integers, `bool`, structs and
   enums, control flow, calls, contracts over arithmetic.
3. Each widening of elaboration widens the generator.

Every pull request runs a fixed number of generated programs from a fixed
seed; a longer run is available on demand.

## Who writes the references

A reference is written from the specification by someone other than the
author of the Rust stage it checks, and neither reads the other's code. A
disagreement is settled against the specification. One the specification
does not settle is a defect in it, recorded as an issue.

## Order

1. The resolution reference, with the comparison command and its job in
   CI, and exporters of the parse trees and the resolved tree.
2. The type-checking reference, with an exporter of the typed tree.
3. The elaboration reference, with an exporter of the core.

The parser's property tests and the first generated programs come with the
first. From the time a reference catches up with its stage, a pull request
that widens the stage widens the reference too.

## Size

| Part | Lines |
|---|---|
| Resolution reference | 800–1,200 |
| Type-checking reference | 2,000–3,000 |
| Elaboration reference | 2,000–3,000 |
| Exporters, in Rust | 500–800 |
| Generator | 500–1,000 |
| Parser property tests, in Rust | about 200 |

The references live in their own Lean library, apart from the model of
the core, which states trusted rules: they are tools for finding
mistakes, not part of what must be believed.

## Trust

Nothing new is trusted, and nothing stops being. The front end stays
outside the trusted base; its references find the second kind of mistake
[TRUST.md](TRUST.md) names, a program accepted that is not what was
meant.

## Decisions

| Decision | Decided |
|---|---|
| How the stages before the core are checked | A full second implementation in Lean of resolution, type checking and elaboration, each compared with the compiler on its own input |
| Parsing | Property tests in Rust; no reference |
| How elaboration's output is compared | Contracts and propositions exactly; bodies by behaviour in the Lean interpreter until chapter 14 fixes elaboration's choices |
| Who writes a reference | Someone other than the author of the Rust stage, from the specification |
| Order | Resolution, type checking, elaboration |
| Generated programs | Mutated litmus programs, then well-typed programs of the first slice, widened with elaboration |
| Erasure and code generation | Later |

## Rules

None: this record decides how the compiler is checked, not the language.
The terms of propositions that exact comparison needs are added to
chapter 14 with the elaboration reference.

Work: [lean-reference-elaboration](../issues/lean-reference-elaboration.md),
[lean-reference-types](../issues/lean-reference-types.md),
[lean-reference-resolution](../issues/lean-reference-resolution.md),
[program-generator](../issues/program-generator.md),
[parser-property-tests](../issues/parser-property-tests.md).

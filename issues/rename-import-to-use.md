# Rename `import` to `use`

- **Kind:** design
- **Status:** open
- **Rules:** `mod.import`, `mod.import.forms`, `mod.import.namespaces`, `mod.import.file`, `mod.import.clash`, `mod.import.c`

## Scope

The owner has decided that `import` is renamed to `use` everywhere, for
now. The construct already behaves as Rust's does, and a different word
buys nothing where the rest of the language is close to Rust.

Later, `import` and `export` are to come back with a different meaning:
dealing with code that is not Proverb.

The work is an RFC, since the keyword is in accepted rules, and then the
change to the specification, the standard library, the examples, the
litmus programs and the parser.

## Questions it must answer

1. What does the C import become for now? `import "header.h" { .. }`
   (`mod.import.c`) is the one form that already deals with code that is
   not Proverb. It could become `use "header.h" { .. }` with the rest and
   move back later, or stay `import` as the first use of the later
   meaning.
2. Do the rule ids `mod.import.*` keep their names? Ids are permanent, and
   the keyword in them would no longer be the keyword.
3. Is `import` reserved meanwhile, and `export` with it, so that the later
   meaning breaks no program?
4. Which decided examples change, and is each change an edit of spelling
   only?

## Where

[spec/16-modules.md](../spec/16-modules.md), imports;
[spec/11-trust-and-c.md](../spec/11-trust-and-c.md), the C import.

## Log

### 2026-12-02, owner's decision

The owner decided to rename `import` to `use` everywhere for now, and to
use `import` and `export` later for dealing with non-Proverb code. An RFC
is to follow.

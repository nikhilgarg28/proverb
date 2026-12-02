# Rename `interface` to `trait`

- **Kind:** design
- **Status:** open
- **Rules:** `gen.interface`, `gen.interface.members`, `gen.interface.super`, `gen.interface.laws`, `gen.impl`, `overview.rule.interfaces`

## Scope

The owner has decided that `interface` is renamed to `trait`. The
construct is Rust's trait with laws added, and a different word buys
nothing where the rest of the language is close to Rust.

The work is an RFC, since the keyword is in accepted rules, and then the
change to the specification, the standard library, the examples, the
litmus programs and the parser.

## Questions it must answer

1. Do the rule ids `gen.interface.*` keep their names? Ids are permanent,
   and the keyword in them would no longer be the keyword.
2. Does the specification's prose say "trait" throughout, including the
   design rule that the language is aware of interfaces and never of
   library types (`overview.rule.interfaces`)?
3. Is `interface` reserved afterwards?
4. Which decided examples change, and is each change an edit of spelling
   only?
5. Is this one RFC with the rename of `import`
   ([rename-import-to-use](rename-import-to-use.md)), or its own?

## Where

[spec/07-generics.md](../spec/07-generics.md).

## Log

### 2026-12-02, owner's decision

The owner decided to rename `interface` to `trait`. An RFC is to follow.

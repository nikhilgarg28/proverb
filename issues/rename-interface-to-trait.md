# Rename `interface` to `trait`

- **Kind:** design
- **Status:** closed
- **Closed by:** the landing of RFC 0004, which implements it
- **Rules:** `gen.trait`, `gen.trait.members`, `gen.trait.super`, `gen.trait.laws`, `gen.impl`, `overview.rule.traits`

## Scope

The owner has decided that `interface` is renamed to `trait`. The
construct is Rust's trait with laws added, and a different word buys
nothing where the rest of the language is close to Rust.

The work is an RFC, since the keyword is in accepted rules, and then the
change to the specification, the standard library, the examples, the
litmus programs and the parser.

## Questions it must answer

1. Does the specification's prose say "trait" throughout, including the
   design rule that the language is aware of interfaces and never of
   library types (`overview.rule.traits`)?
2. Is `interface` reserved afterwards?
3. Which decided examples change, and is each change an edit of spelling
   only?
4. How are the rule ids renamed? The owner has decided that they change
   now; see [rename-import-to-use](rename-import-to-use.md), question 3.

## Where

[spec/07-generics.md](../spec/07-generics.md).

## Log

### 2026-12-02, owner's decision

The owner decided to rename `interface` to `trait`. An RFC is to follow.

### 2026-12-02, owner's answers

The rule ids `gen.trait.*` are renamed now and not kept: the language
is pre-alpha. This is to be done in a single RFC with
[rename-import-to-use](rename-import-to-use.md) and
[derive-for-classes](derive-for-classes.md).

### 2026-12-02, RFC 0004 accepted

The owner accepted RFC 0004, which covers this. The questions above are
answered there. This stays open until the rewrite and the implementation
land.

### 2026-12-02, landed

Implemented with RFC 0004: the specification, library, examples and
tests use the new spelling, the parser reports the old one (P0017), and
the rule ids are renamed.

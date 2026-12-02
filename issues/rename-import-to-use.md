# Rename `import` to `use`

- **Kind:** design
- **Status:** closed
- **Closed by:** the landing of RFC 0004, which implements it
- **Rules:** `mod.use`, `mod.use.forms`, `mod.use.namespaces`, `mod.use.file`, `mod.use.clash`, `mod.use.c`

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

1. Is `import` reserved meanwhile, and `export` with it, so that the later
   meaning breaks no program?
2. Which decided examples change, and is each change an edit of spelling
   only?
3. How are the rule ids renamed? The owner has decided that they change
   now. The ids are recorded in `design/rfcs/legacy-rules.txt`, cited by
   every example and issue, and described as permanent in `AGENTS.md`, so
   the RFC says what the new ids are and makes the rename in one step.

Answered by the owner: the C import becomes `use "header.h" { .. }` for
now, with the rest.

## Where

[spec/16-modules.md](../spec/16-modules.md), imports;
[spec/11-trust-and-c.md](../spec/11-trust-and-c.md), the C import.

## Log

### 2026-12-02, owner's decision

The owner decided to rename `import` to `use` everywhere for now, and to
use `import` and `export` later for dealing with non-Proverb code. An RFC
is to follow.

### 2026-12-02, owner's answers

The C import is written with `use` for now, like every other import. The
rule ids `mod.use.*` are renamed now and not kept: the language is
pre-alpha. This is to be done in a single RFC with
[rename-interface-to-trait](rename-interface-to-trait.md) and
[derive-for-classes](derive-for-classes.md).

### 2026-12-02, RFC 0004 accepted

The owner accepted RFC 0004, which covers this. The questions above are
answered there. This stays open until the rewrite and the implementation
land.

### 2026-12-02, landed

Implemented with RFC 0004: the specification, library, examples and
tests use the new spelling, the parser reports the old one (P0017), and
the rule ids are renamed.

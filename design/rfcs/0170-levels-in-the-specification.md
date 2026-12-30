# RFC 0170: Levels in the logical layer and Core

- **Status:** accepted
- **Issue:** issues/type-levels.md
- **Supersedes:** none

## Summary

Move the rules accepted in [RFC 0159](0159-type-levels.md) into the chapters
that define logical code and Core. The decision and its examples are unchanged.

## Motivation

A reader checking why a generic lemma applies to Heap's stakes needs to
find the rule next to the classification of logical types. The descriptions
of inductive types and trait values still assume a single universe.

## Design

Keep the original identifiers and the link from the accepted RFC. Chapter 5
gives the source rules, chapter 13 gives the kernel rules, and the chapters
on inductive types and trait values use the levels that these rules specify.
The heading after `logic.classify` changes with the insertion of the section.
Chapter 166 now links to chapter 5 for the definition of an ordinary type and the restrictions on type parameters.

## Rules

None: process only.

## Reworded rules

| Rule |
|---|
| `logic.classify` |
| `logic.level` |
| `logic.level.param` |
| `logic.level.arg` |
| `mach.type.records` |
| `mach.type.arg` |
| `core.level` |
| `core.level.check` |
| `core.kernel.level` |
| `core.syntax.terms` |
| `core.any.kernel` |
| `core.decl.inductive` |
| `core.decl.inductive.group` |
| `types.logical.recursive` |

## Interactions

The examples and their expected results remain those of RFC 0159. Moving
the text has no effect on erasure, checking, diagnostics or runtime behavior.

## Alternatives

Leaving the rules in chapter 159 would keep two descriptions of the levels
of inductive types and of the constants that can take level arguments.

## Prior art

RFC 0100 also lists rewordings that bring the text in line with an earlier
decision.

## Unresolved questions

None.

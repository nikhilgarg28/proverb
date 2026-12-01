# The Proverb specification

The specification states the language as rules. Questions that are not
settled, and rules that are provisional, are tracked in `issues/` at the
top of the repository and not in the chapters.

## Reading order

| Chapter | Subject |
|---|---|
| [01-overview](01-overview.md) | Goals, sorts of things, notation |
| [02-types](02-types.md) | Runtime and logical types, classes of types |
| [03-values-and-places](03-values-and-places.md) | Ownership, modes, places, open and whole, drop |
| [04-functions](04-functions.md) | Functions, contracts, accessors, closures |
| [05-logic](05-logic.md) | The logical layer |
| [06-operations](06-operations.md) | Proved and checked operations, control flow, loops |
| [07-generics](07-generics.md) | Interfaces, laws, implementations |
| [08-permissions](08-permissions.md) | Resources, locations, tokens, the token rules |
| [09-memory](09-memory.md) | Memory tokens and primitives, unions |
| [10-lifetimes](10-lifetimes.md) | The lifetime library and its trusted rules |
| [11-trust-and-c](11-trust-and-c.md) | Trusted declarations, C interop, compilation |
| [12-deferred](12-deferred.md) | What the first version leaves out |
| [13-core](13-core.md) | The core calculus: syntax, checking, run-time semantics, soundness |
| [14-elaboration](14-elaboration.md) | The translation from the surface language to the core |
| [15-text](15-text.md) | Strings, characters, literals, formatting |
| [16-modules](16-modules.md) | Modules, packages, visibility |
| [17-packages](17-packages.md) | Manifests, dependency identities, discovery, resolution, and distribution |

## Conventions

**Rules.** A rule has an identifier and one paragraph:

> r[values.modes.unmarked]
> An unmarked parameter takes its argument by value.

Identifiers are stable. Text may be revised; an identifier is never reused
for a different rule.

**Examples.** Code blocks are Proverb unless marked. A block may end with a
verdict comment: `// accept` or `// reject: rule.id`. The `litmus/` directory
holds the same kind of program as separate files.

**What is trusted.** The specification separates three things: the core
rules (which a kernel checks against), the trusted rule sets of chapters 8
to 10 (each a short list, stated in full), and trusted C declarations
(chapter 11). Everything else is derived and checked.

## Structure of the definition

The surface language of these chapters is defined by elaboration into a
small core calculus. Only the core, the trusted rule sets and the trusted C
declarations are trusted. A model of the core as an executable interpreter
is the reference against which the litmus corpus is run.

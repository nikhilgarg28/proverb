# When must a combination of traits supply another implementation?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0173 and implementation of conditional trait obligations
- **Rules:** `gen.whenever.anchor`, `gen.whenever.guard`, `gen.whenever.acyclic`, `gen.whenever.owner`, `gen.whenever.requires`, `gen.whenever.regions`, `gen.whenever.coverage`, `gen.whenever.use`

## Question

Should [RFC 0173](../design/rfcs/0173-whenever-traits.md) require the
owner of each anchor implementation to supply every conditional
implementation enabled by its guard? For example, should a borrow between
two hashable representations require a checked trace agreement even
before anyone calls a lookup function?

The draft uses a separate named trait, one anchor and explicit generic
implementation bounds. Keeping ordinary optional compatibility traits
would place the obligation on each consumer. A method-level bound can
restrict a call but cannot demand a separate implementation on every
qualifying part of a generic anchor.

## Choices for review

See the [open questions and acceptance criteria](../design/rfcs/0173-whenever-traits.md#unresolved-questions).

- **Core.** Pass additional checked evidence where the premises meet, or
  package a function from guard evidence with the anchor. The former
  changes generic signatures, the latter changes anchor dictionaries.
  Either must preserve RFC 0089 and prevent circular evidence.
- **Coverage.** Keep symbolic prerequisites as assumptions, or split
  recursively on their implementation heads. The first can demand a
  provider for an impossible region. The second needs a termination and
  compile-time argument consistent with RFC 0044. In particular, should
  an anchor such as `impl<Q> Base<Q> for Key` be rejected when its only
  possible provider needs `Q: Mark`? The draft keeps RFC 0044. Permitting
  this bound would need a separate termination argument.
- **Libraries.** Flag new obligations and newly active guards as potentially
  breaking, or constrain which declarations may be added later. Decide
  whether public anchors require publicly nameable conditional traits and
  guards. A private requirement could prevent downstream implementation.
- **Grammar.** A contextual keyword preserves existing identifiers. A
  reserved word would require a migration for those identifiers.
- **Scope.** Keep the initial restrictions or extend them after separate
  evidence and coherence reviews. Projected bounds remain a separate
  proposal in RFC 0099.

## Log

### 2026-12-27, std borrowing laws discussion

The owner requested a draft with `whenever`, an anchor and explicit
generic coverage. Recorded the proposal, its open choices and package
examples for review. No language rule has been accepted by this request.

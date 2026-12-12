# 63. Proposed: which logic bodies proof search sees (RFC 0063)

**Every rule in this chapter is from
[RFC 0063](../design/rfcs/0063-search-visible-bodies.md), a draft. None
binds or is implemented.** On acceptance, the new rules join chapter 5
and the revised rules replace their current text in chapters 5, 22 and
30.

## New rules

r[logic.fn.recursive]
A logic fn is *recursive* when its body calls it, or when it declares
`#[decreases]`. A logic fn whose body calls a recursive fn is not
recursive for that reason. Mutual recursion does not exist
(`logic.fn.total`), so no other case arises.

r[logic.search.bodies]
Proof search *sees* a logic fn's body at a point of a declaration when
the fn is not recursive (`logic.fn.recursive`), and either:

- the declaration may open the fn with `unfold!` there
  (`logic.unfold.helpers`, `logic.unfold.lookup`, `logic.unfold.defaults`,
  `logic.unfold.generic`), or
- the fn is `open` (`logic.fn.open`), its name is visible there, and,
  for an implementation member, its implementation can be selected
  there (`logic.unfold.generic`).

Where search sees a body, each step of a hole's search (a known fact,
`compute`, `linear`; `logic.hole`) may replace an application of the fn
by its unfolding (`logic.unfold.application`), any number of times, in
the goal and in the facts. A body search does not see is opened only by
a written `unfold!` (`logic.unfold.scope`, `logic.unfold.open`). A
seen body is a body dependency of the proof, as an explicit opening is
(`logic.unfold.dependencies`). The kernel's comparison is unchanged.

r[logic.fn.open]
`open` before `logic fn` marks a pure logic fn that has a body, free or
an implementation member, as *open*. Its body may be opened by `unfold!`
(chapter 22) and is seen by search (`logic.search.bodies`) wherever its
name is visible and, for a member, its implementation can be selected.
`open` is an error on a recursive fn, a permission step, a runtime or
`extern` fn, a declaration without a body, and a trait's member
declaration. An `open` fn's body is part of its interface: a change to
the body, or removing `open`, is a change to the fn's interface for
every user (`logic.unfold.dependencies`), and a `spec mod` writes it
with its body (`mod.spec.items`).

r[logic.fn.open.privacy]
The body of an `open` fn names only declarations, fields and helpers
that are visible wherever the fn is: the rule a signature follows
(`logic.unfold.privacy`). A body naming a less visible one is an error
at that name.

r[logic.prop.opaque]
A `prop` declared with `;` in place of its arms is *opaque*. It has no
arms: it is never built with `Name::Arm @ ..`, and a `match` on a proof
of it is an error. A proof of it comes only from a trusted
declaration's result or `gives`, or from a parameter or a fact that
holds one. Search never sees through it (`logic.search.bodies`). In the
core it is an opaque definition of type `Π params. Prop` with value
`True` (`core.syntax.decls`): the value shows that assuming the
proposition proves nothing false, and is never unfolded.

## Revised rules

`logic.fn.opaque`, revised: A source logic fn's body is opened at a call
by an authorized `unfold!` (chapter 22), or by proof search where it
sees the body (`logic.search.bodies`). A recursive fn's body is opened
only by `unfold!`. The kernel's comparison is unchanged. Signatures and
declared lemmas remain usable without an opening.

`logic.unfold.scope`, revised: the last sentence reads: No wildcard,
recursive reveal or implicit source body opening is introduced by
`compute`, `linear`, proof holes or conversion beyond the bodies search
sees (`logic.search.bodies`): elsewhere, a goal is proved through a body
only where `unfold!` names it.

`logic.unfold.open`, revised: the last sentence reads: Neither the
search nor any other conversion opens or folds an application that no
written `unfold!` names, unless search sees its body
(`logic.search.bodies`).

`logic.unfold.helpers`, revised: adds: An `open` fn
(`logic.fn.open`) may be opened from any context where its name is
visible.

`logic.unfold.lookup`, revised: adds: An `open` implementation member
may be opened from any context where it is visible and its
implementation can be selected (`logic.unfold.generic`).

`logic.unfold.dependencies`, revised: adds: A body seen by search
(`logic.search.bodies`) is recorded as an explicit opening is. An `open`
fn's body is part of its interface and fingerprint.

`logic.hole.linear.never`, revised: `linear` never opens a definition
other than by seeing its body (`logic.search.bodies`), applies a
library lemma, instantiates a quantifier, multiplies two atoms, or reads
`||`, `==>` or a quantified fact.

`syntax.fn`, revised:

```
function    = (`trusted` string)? (`open`? `logic` | `extern`)? `fn` name generics?
              `(` list(attr* param) `)` (`->` result)?
              (where | needs | gives)* ( block | `;` )
```

`syntax.lex.contextual`, revised: adds `open`, a name except directly
before `logic`.

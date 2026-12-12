# 63. Proposed: which logic bodies proof search sees (RFC 0063)

**Every rule in this chapter is from
[RFC 0063](../design/rfcs/0063-search-visible-bodies.md), proposed. None
binds or is implemented.** On acceptance, the new rules join chapter 5
and the revised rules replace their current text in chapters 5, 16, 17,
22, 30 and 51. Sentences marked (S1), (S3) or (S4) follow the
recommended option of that open question in
`issues/logic-body-visibility.md`, and change if the owner picks
another.

## New rules

r[logic.fn.recursive]
A logic fn is *recursive* when its body calls it, or when it declares
`#[decreases]`. A call counts when it names the fn's declaration. A call
of a trait member through a type parameter's evidence names the trait's
member, not any implementation's, and stays closed to search
(`logic.unfold.generic`), so no cycle through dispatch is ever unfolded.
A logic fn whose body calls a recursive fn is not recursive for that
reason. Mutual recursion does not exist (`logic.fn.total`).

r[logic.search.bodies]
Proof search *sees* a logic fn's body at a point of a declaration when
the fn is not recursive (`logic.fn.recursive`), is not an opaque
proposition (`logic.prop.opaque`), and either:

- the declaration may open the fn with `unfold!` there
  (`logic.unfold.helpers`, `logic.unfold.lookup`, `logic.unfold.defaults`,
  `logic.unfold.generic`) (S1), or
- the fn is `open` (`logic.fn.open`), its name is visible there, and,
  for an implementation member, its implementation can be selected
  there (`logic.unfold.generic`).

Where search sees a body, each step of a hole's search (a known fact,
`compute`, `linear`, and the evaluation facts are read up to;
`logic.hole`) may replace an application of the fn by its unfolding
(`logic.unfold.application`), in the goal and in the facts. Unfolding
repeats until no application of a seen body is left. It ends, since a
seen body is not recursive and its calls through trait evidence stay
closed. Where the terms it builds pass the search's size limit, the hole
fails with an error that names the limit, as `linear`'s caps do
(`logic.hole.linear.fail`). No search step, evaluation included, unfolds
a recursive fn or an opaque proposition: those open only by a written
`unfold!`, and an opaque proposition not even so.

Where a proof of `P` stands where `Q` is expected, `P` and `Q` are also
compared with the seen bodies unfolded (`logic.unfold.open`) (S4).

A seen body is a body dependency of the proof, as an explicit opening is
(`logic.unfold.dependencies`). The kernel's comparison is unchanged.

r[logic.fn.open]
`open` before `logic fn` marks a pure logic fn that has a body, free or
an implementation member, as *open*. Its body may be opened by `unfold!`
(chapter 22) and is seen by search (`logic.search.bodies`) wherever its
name is visible and, for a member, its implementation can be selected,
in other crates and packages too. `open` is an error (P0255) on a
recursive fn, a permission step, a declaration without a body, and a
trait's member declaration. On a private fn it is allowed. An `open`
fn's body is part of its interface: a change to the body, or removing
`open`, is a change to the fn's interface for every user
(`logic.unfold.dependencies`).

r[logic.fn.open.privacy]
The body of an `open` fn names only declarations, fields and helpers
whose effective visibility (`mod.vis.signature`) reaches wherever the
fn's does, the rule a signature follows (`logic.unfold.privacy`). A body
naming a less visible one is an error at that name (P0257) (S3).

r[logic.prop.opaque]
A `prop` declared with `;` in place of its arms is *opaque*. It differs
from `prop P {}`, which has no arms and is never proved. An opaque
proposition is never built with `Name::Arm @ ..`; a `match` on a proof of
it is an error (P0256); `unfold!` of it is an error at the `unfold!`
(`logic.unfold.checked`). A proof of it comes only from the trust base
(`trust.base`): a trusted declaration of std or an imported trusted C
declaration, or, under RFC 0011, `assume!` in a trusted body. Code may
also receive one as a parameter or a fact. Search never sees through it.
In the core it is a definition of type `Π params. Prop` with value
`True`, marked opaque (`core.syntax.decls`): the kernel admits it and
never unfolds it, as Lean's `opaque` constants carry a value. The value
shows that assuming the proposition proves nothing false.

## Revised rules

`logic.fn.opaque`, revised: A source logic fn's body is opened at a call
by an authorized `unfold!` (chapter 22), or by proof search where it
sees the body (`logic.search.bodies`). A recursive fn's body is opened
only by `unfold!`. The kernel's comparison is unchanged. Signatures and
declared lemmas remain usable without an opening.

`logic.hole`, revised: "a fact already known at that point, up to
evaluation" reads "up to evaluation and the bodies search sees
(`logic.search.bodies`); evaluation unfolds no recursive fn".

`logic.hole.fact`, revised: the last sentence reads: Reading a fact this
way opens no definition but the bodies search sees
(`logic.search.bodies`).

`logic.hole.linear`, revised: "an atom is never opened" reads "an atom
is opened only where search sees its body (`logic.search.bodies`); what
is left is an atom".

`logic.hole.linear.never`, revised: `linear` never opens a definition
other than by seeing its body (`logic.search.bodies`), applies a
library lemma, instantiates a quantifier, multiplies two atoms, or reads
`||`, `==>` or a quantified fact.

`logic.unfold.helpers`, revised: "Publication exposes a function's
signature, not permission to open its body" reads "Publication exposes a
function's signature; an `open` fn (`logic.fn.open`) also exposes its
body, and may be opened from any context where its name is visible".
"Helper calls inside an opened body remain opaque until separately
opened" reads "Helper calls inside an opened body stay closed unless
search sees their bodies (`logic.search.bodies`) or they are separately
opened".

`logic.unfold.lookup`, revised: adds: An `open` implementation member
may be opened from any context where it is visible and its
implementation can be selected (`logic.unfold.generic`).

`logic.unfold.scope`, revised: "calls introduced by the expanded body
stay opaque until separately opened" reads "stay closed unless search
sees their bodies or they are separately opened". The last sentence
reads: No wildcard, recursive reveal or implicit source body opening is
introduced by `compute`, `linear`, proof holes or conversion beyond the
bodies search sees (`logic.search.bodies`): elsewhere, a goal is proved
through a body only where `unfold!` names it.

`logic.unfold.open`, revised: the last sentence reads: Neither the
search nor any other conversion opens or folds an application that no
written `unfold!` names, unless search sees its body
(`logic.search.bodies`) (S4).

`logic.unfold.checked`, revised: "bodyless trusted declarations" reads
"bodyless trusted declarations, opaque propositions
(`logic.prop.opaque`)".

`logic.unfold.dependencies`, revised: adds: A body seen by search
(`logic.search.bodies`) is recorded as an explicit opening is. An `open`
fn's body is part of its interface and fingerprint. "No opening
authorizes importing an external compilation unit's bodies for
checking" reads "No opening authorizes importing an external compilation
unit's bodies for checking, except the bodies of its `open` fns, which
are part of their interfaces".

`logic.unfold.diagnostic`, revised: "uses the opaque signature" reads
"uses the signature, with the bodies search sees". When a failed hole's
goal or facts mention a fn whose body search does not see, the error
names the fn and says why: it is recursive, or it is closed outside its
module; `unfold!` (where allowed) or `open` would show it.

`mod.vis.signature`, revised: the last sentence reads: Publishing a
logical function's declaration does not expose its body unless it is
`open` (`logic.fn.open`).

`mod.dependency.exposure`, revised: "Logical calls remain opaque by
default under logic.fn.opaque" reads "Logical calls expose no body but
an `open` fn's (`logic.fn.open`), which is part of the declaration".

`mod.spec.items`, revised: an `open logic fn` is a complete item: a
spec writes it with its body.

`mod.spec.final`, revised: the limit on an `unfold!` written in a spec
also applies to the body of an `open logic fn` written in a spec: it
resolves no name to a declaration written inside an implementation.

`syntax.fn`, revised:

```
function    = (`trusted` string)? (`open`? `logic` | `extern`)? `fn` name generics?
              `(` list(attr* param) `)` (`->` result)?
              (where | needs | gives)* ( block | `;` )
```

`syntax.lex.contextual`, revised: adds `open`, a name except directly
before `logic`. So `open fn` is a name followed by `fn`: a syntax error.

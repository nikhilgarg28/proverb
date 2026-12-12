# 63. Proposed: which logic bodies proof search sees (RFC 0063)

**Every rule in this chapter is from
[RFC 0063](../design/rfcs/0063-search-visible-bodies.md), accepted by the
owner on 2026-12-12. None is implemented yet.** On acceptance, the new rules join chapter 5
and the revised rules replace their current text in chapters 5, 16, 17,
22, 30 and 51. Sentences marked (S3) or (S4) follow the
option the owner chose for that question on 2026-12-12 (both "yes";
`issues/logic-body-visibility.md`).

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
the fn is `open` (`logic.fn.open`), its name is visible there, and, for
an implementation member, its implementation can be selected there
(`logic.unfold.generic`). Search sees no other body: a logic fn that is
not `open` is closed to search everywhere, its own module included, and
is opened only by a written `unfold!` or `rewrite E => unfold!(E);`
(`logic.rewrite.unfold`). An `open`
fn is never recursive (`logic.fn.recursive`) nor an opaque proposition
(`logic.prop.opaque`).

Where search sees a body, each step of a hole's search (a known fact,
`compute`, `linear`, and the evaluation facts are read up to;
`logic.hole`) may replace an application of the fn by its unfolding
(`logic.unfold.application`), in the goal and in the facts. Unfolding
repeats until no application of a seen body is left. It ends, since a
seen body is not recursive and its calls through trait evidence stay
closed. Unfolding builds shared terms and unfolds on demand; a goal
whose unfolding passes 64 unfoldings or 4096 term nodes fails with an
error that names the limit, as `linear`'s caps do
(`logic.hole.linear.fail`) (the numbers are provisional, to be set by
measurement when this is built). No search step, evaluation included, unfolds
a recursive fn or an opaque proposition: those open only by a written
`unfold!` or `rewrite E => unfold!(E);`, and an opaque proposition not even so.

Where a proof of `P` stands where `Q` is expected, `P` and `Q` are also
compared with the seen bodies unfolded and the active rewrites applied
(`logic.rewrite.compare`, `logic.unfold.open`) (S4). So `_` and a written
proof `h` agree on what a comparison may open: a hole only adds its
other steps (`linear`, case analysis, facts).

A seen body is a body dependency of the proof, as an explicit opening is
(`logic.unfold.dependencies`). The kernel's comparison is unchanged.

r[logic.rewrite.unfold]
A rewrite to an unfolding, `rewrite E => unfold!(E);` where `E` is an
application of a logic fn (`logic.rewrite`), with no `using`, has its
proof of `E === unfold!(E)` found by reflexivity (`logic.unfold.scope`).
It needs what that `unfold!` needs (`logic.unfold.helpers`,
`logic.unfold.lookup`) and is a rewrite in every respect: it is active
from the statement to the end of the enclosing block; it applies to the
facts in scope, to facts that arrive later, to what is to be proved, and
to every comparison of propositions, a proof passed where another is
expected included (`logic.rewrite.compare`) (S4); `E` is one term, not a
pattern, matched up to evaluation; and `E` may not occur in its
unfolding (`logic.rewrite.limits`, checked after the expansion, chapter
22). There is no separate statement for it (owner, 2026-12-12 18:40Z).

So it opens that application, one layer. Rewrites apply in the order
written, so unfolding proceeds outside in: to see `sum_to(2)` down to
`0`, the author writes `rewrite sum_to(2) => unfold!(sum_to(2));`, then
the same for `sum_to(1)` and `sum_to(0)`. The calls in a layer stay
closed unless search sees their bodies or they are opened too. An
unfolding equation obtained any other way, `prove!(E === unfold!(E))`
included, is an ordinary equality and opens nothing (`logic.eq.use`,
`logic.unfold.scope`): only a rewrite changes comparison. It may be
named and then used by a rewrite: `let e = prove!(E === unfold!(E));
rewrite E => unfold!(E) using e;`.

r[logic.fn.open]
`open` before `logic fn` marks a pure logic fn as *open*. It is part of
the fn's signature. It may be written on a free logic fn with a body, on
a member with a body of an implementation that implements no trait, and
on a trait's logic member, with or without a default body. A trait's
member and each implementation's member for it agree: the
implementation's member is `open` exactly when the trait's is, and a
difference either way is an error at the implementation's member
(P0258), as any other difference from the trait's signature is. An open
fn's body may be opened by `unfold!` (chapter 22) and is seen by search
(`logic.search.bodies`) wherever its name is visible and, for a member,
its implementation can be selected, in other crates and packages too.
Through a type parameter's evidence no implementation is selected, so a
trait's `open` member stays closed there (`logic.unfold.generic`). An
`open` trait member's default body, in an implementation that inherits
it, is that implementation's body: it is seen and may be opened where
the implementation is selected (revised `logic.unfold.defaults`). `open`
is an error (P0255) on a recursive fn, on a permission step, on a free
or implementation declaration without a body, and on a trait member
whose default body is recursive; an implementation's member for an
`open` trait member that is recursive or has no body is an error there
(P0255). On a private fn it is allowed. An `open` fn's body is part of
its interface: a change to the body, or removing `open`, is a change to
the fn's interface for every user (`logic.unfold.dependencies`); for a
trait's member, adding or removing `open` changes what every
implementation must write.

r[logic.fn.open.privacy]
The body of an `open` fn names only declarations, fields and helpers
whose effective visibility (`mod.vis.signature`) reaches wherever the
fn's does, the rule a signature follows (`logic.unfold.privacy`). A body
naming a less visible one is an error at that name (P0257) (S3). The
check is on the expanded body: an `unfold!` written in the body is
expanded first, as for a signature (`logic.unfold.signature`), so
`pub open logic fn outer(n: Nat) -> Nat { unfold!(inner(n)) }` is
rejected when `inner`'s body names a less visible helper.

r[logic.prop.opaque]
A `prop` declared with `;` in place of its arms is *opaque*. It differs
from `prop P {}`, which has no arms and is never proved. An opaque
proposition is never built with `Name::Arm @ ..`; a `match` on a proof of
it is an error (P0256); `unfold!` of it is an error at the `unfold!`
(`logic.unfold.checked`). A proof of it comes only from the trust base
(`trust.base`): a trusted declaration of std or an imported trusted C
declaration, or, under RFC 0011, `assume!` in a trusted body. Code may
also receive one as a parameter or a fact, and search may reuse such a
proof as any fact. Search never manufactures one: no step, `compute`
included, sees through it. No conversion equates it with `True`, with
another opaque proposition, or with itself at other arguments (`Done(1)`
and `Done(2)` are different propositions).
In the core it is a definition of type `Π params. Prop` with value
`True`, marked opaque (`core.syntax.decls`): the kernel admits it and
never unfolds it, as Lean's `opaque` constants carry a value. The value
shows that assuming the proposition proves nothing false.

## Revised rules

`gen.trait.default.contract`, revised: "Inherited defaults stay opaque"
reads "Inherited defaults stay opaque, except an `open` trait member's
default (`logic.fn.open`)".

`logic.rewrite.compare`, revised: "then every occurrence of `t` is
replaced by `u` for each active rewrite in the order written, then the
result is evaluated again" reads "then, for each active rewrite in the
order written, every occurrence of `t` is replaced by `u` and the result
is evaluated again". Evaluating between rewrites lets a later rewrite
match what an earlier one produced: after `rewrite sum_to(2) => unfold!(sum_to(2));` the body's
`sum_to(2 - 1)` is `sum_to(1)` when `rewrite sum_to(1) => unfold!(sum_to(1));` is applied.

`logic.hole.linear.facts`, revised: "No other call is computed" reads
"No other call is computed; an application of an `open` fn is replaced
by its body, and the active rewrites applied, before atoms are read
(`logic.search.bodies`, `logic.rewrite.unfold`), and what is left is an
atom".

`logic.fn.opaque`, revised: A source logic fn's body is opened at a call
by an authorized `unfold!` (chapter 22), by a rewrite to an unfolding in
scope (`logic.rewrite.unfold`), or by proof search where the fn is
`open` (`logic.search.bodies`). A fn that is not
`open` stays closed to search in its declaring module too. The kernel's comparison is unchanged. Signatures and
declared lemmas remain usable without an opening.

`logic.hole`, revised: "a fact already known at that point, up to
evaluation" reads "up to evaluation, the bodies search sees
(`logic.search.bodies`) and the active rewrites (`logic.rewrite.compare`);
evaluation unfolds no other body".

`logic.hole.fact`, revised: the last sentence reads: Reading a fact this
way opens no definition but the bodies search sees
(`logic.search.bodies`), after the active rewrites.

`logic.hole.linear`, revised: "an atom is never opened" reads "an atom
is opened only where search sees its body (`logic.search.bodies`) or
an active rewrite replaces it (`logic.rewrite.unfold`); what is left is
an atom".

`logic.hole.linear.never`, revised: `linear` never opens a definition
other than by seeing its body (`logic.search.bodies`) or through an
active rewrite (`logic.rewrite.unfold`), applies a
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

`logic.unfold.defaults`, revised: adds: An `open` trait member's
default body (`logic.fn.open`) is the exception. An implementation that
inherits it has it as its own body, which is seen and may be opened
where that implementation is selected; through a type parameter's
evidence it stays closed.

`logic.unfold.lookup`, revised (module as the unit, owner 2026-12-12
18:43Z): the first sentence reads "To open an implementation member's
logical body, the opening must stand in the member's resolved declaring
module or a descendant in the same resolved module tree, in any
declaration there: a free fn, or a member of an implementation for any
receiver." The sentence "No context is gained by a free function,
caller, alias, nested named helper, trait default or release
specialization" reads "No permission is gained by an alias, an import, a
trait default or release specialization". The rest stands: the callee
must be visible and resolve to one explicitly supplied member of a
unique applicable implementation, and ancestors and siblings gain
nothing. So an implementation member opens by the same module rule as a
free fn (`logic.unfold.helpers`). Adds: An `open` implementation member
may be opened from any context where it is visible and its
implementation can be selected (`logic.unfold.generic`).

`logic.unfold.context`, revised: adds: An implementation context
neither grants nor limits body access (`logic.unfold.lookup`); it still
says which separate implementation blocks are one implementation for
the rules that ask.

`logic.unfold.scope`, unchanged in its first sentences: obtaining or
retaining an unfolding equation does not change logical comparison;
`rewrite E => unfold!(E);` (`logic.rewrite.unfold`) is a rewrite, not an equation.
"calls introduced by the expanded body stay opaque until separately
opened" reads "stay closed unless search sees their bodies or they are
separately opened". The last sentence reads: No wildcard, recursive
reveal or implicit source body opening is introduced by `compute`,
`linear`, proof holes or conversion beyond the bodies of `open` fns
(`logic.search.bodies`): elsewhere, a goal is proved through a body
only where a written `unfold!` or `rewrite E => unfold!(E);` names that application.

`logic.unfold.open`, revised: the last sentence reads: Neither the
search nor any other conversion opens or folds an application that no
written `unfold!` or active `rewrite E => unfold!(E);` names, unless search sees its
body (`logic.search.bodies`) (S4).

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
names the fn and says why, and suggests the local remedy first. Where
the declaration may open the fn: "`f` is closed to proof search", with
help writing `rewrite E => unfold!(E);`; when an unfolding equation of
that application (`E === unfold!(E)`) is in scope but no rewrite uses
it, the help says the equation opens nothing and shows the rewrite.
Where it may not:
"`f` is closed and its body cannot be opened here", with help naming a
lemma or law the fn's module or trait exports, if any. Through a type
parameter's evidence: "the implementation is determined by `T: Tr`",
with help to use a law the trait declares. It does not suggest marking
a fn `open`, which is an interface decision for the fn's author.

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

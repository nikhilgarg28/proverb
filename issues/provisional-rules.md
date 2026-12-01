# Rules written without a decision

- **Kind:** decision
- **Status:** open

## Question

Each rule below was written to make the specification complete and was not decided. Confirm or change each.

These rules are in the specification as the drafter wrote them and have not
been confirmed.

| Rule | What to confirm |
|---|---|
| `logic.forms` | `snap(x)`, `model(x)`, `final(x)`, `prove(P)` spelled without `!` |
| `text.lit.interface` | A string literal as a value of a type that implements `Literal` |
| `text.fmt.holes` | The grammar of holes |
| `fn.closure.forward` | Passing a received closure on |
| `static.mut` | The notation `impl static mut NAME: T` and the conditional `gives` used to state `acquire` and `release` |
| `ops.for.facts` | A `for` over an iterator keeps no facts of its own |
| `perm.tuple` | Tuples of permissions are needed shared only |
| `ops.using.order` | Exits and drops interleaved in reverse order of declaration |
| `ops.using.key` | The key named by a tuple pattern, `using (k, name) = e;` |
| `life.lend` | `lend` and `lend_mut` trusted rather than written with one-field views; the rule *Lend held* is stated in words |
| `gen.interface.assoc-bound` | A bound on an associated type of an interface built on |
| `gen.derive.shape` | The shape types and the view of a value as its shape |
| `const.expr` | What a constant's initializer may contain |
| `core.ctx.own.cell` | An initialized cell is the home of what its value holds |
| `core.check.drop-def` | A destructor is checked as taking `self` by value |
| `core.check.accessor.pass` | Returning a yielded place passes the access to the caller |
| `values.alias.exclusive` | The root of a `&mut` alias is unreadable in logical code too |
| `values.alias.tuple` | Tuple patterns for an alias of a tuple of places |
| `logic.eq.use` | Equalities are used through `sym`, `trans`, `congr`, `subst`; a hole does not rewrite |
| `logic.match.refine` | A `match` on a logical variable replaces it in the goal and in the facts in scope |
| `logic.rewrite.compare` | The order of evaluation and replacement when comparing under active rewrites |
| `logic.unreachable` | Callable from runtime code |
| `types.param.logical` | A user-declared opaque logical type qualifies; a logical type argument is a variable |
| `values.modes.operators` | Comparison operators borrow; arithmetic operators take by value |
| `values.match.assign` | Assigning a `&mut` scrutinee in an arm that binds nothing |
| `fn.contract.return` | An explicit proof for a `gives` entry is attached to the returned expression with `#` |
| `fn.accessor.one` | A tuple of places as an accessor result |
| `ops.checked.elide` | Dropping overflow checks that `linear` proves dead |
| `ops.result-facts` | Built-in operators give facts about their results |
| `ops.index` | The shape of `Index`: a permission parameter and a logic member for the bound |
| `ops.for.kept` | A `for` keeps no fact about its loop variable (pending O-1) |
| `mem.lend.slice` | `with_raw` for slices |
| `mem.inline.forget` | `forget_empty` as a primitive |
| `core.*`, `elab.*` | Chapters 13 and 14 are a first statement of the core and the elaboration. The checking rules are given for the main forms, not all; the soundness statement is unproved |
| `mem.abandon` | The argument that leaving out the read is sound has not been written against the memory model |
| `mem.containers.release` | `Book<a>` and the block-counting convention are named, not defined |
| `life.rules` | The eleven rules are named and described; their exact signatures are not written |

The following clauses were exposed as unchosen consequences of the package
proposal during PR #36 review. The package model and the policies recorded
in its acceptance log remain accepted; these narrower choices do not.

| Rule | What to confirm |
|---|---|
| `pkg.source` | Whether a manifest inside another package's source root starts a separate boundary or is rejected |
| `pkg.target` | Whether an executable package can also be imported as a dependency |
| `pkg.identity.nominal` | Portable local-location identity and equivalence of path spellings; identities of fetched path siblings |
| `pkg.identity.declaration`, `pkg.override` | Which nominal identity a cross-identity replacement receives, including when its declared identity also occurs independently |
| `pkg.path`, `pkg.resolve` | Whether a direct local path with a distributed identity implicitly replaces a remote requirement for that identity or needs an explicit root override |
| `pkg.workspace` | Root selection when invoking a member directly, and the exact root-plus-package form |

Options and recommendations are in [package formats](package-formats.md),
[resolution details](package-resolution-details.md), and
[build interfaces](package-build-interfaces.md). Root trusted-import
admission is a [separate new policy question](package-trust-policy.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, PR #36 review

Listed the package clauses whose consequences were not settled by the
initial proposal. Kept previously approved package policies separate from
these implementation-blocking decisions; expanded the acceptance log rather
than treating its earlier abbreviated list as the entire approval.

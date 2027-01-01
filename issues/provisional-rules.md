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
| `text.lit.trait` | A string literal as a value of a type that implements `Literal` |
| `text.fmt.holes` | The grammar of holes |
| `fn.closure.forward` | Passing a received closure on |
| `static.mut` | The notation `impl static mut NAME: T` and the conditional `gives` used to state `acquire` and `release` |
| `ops.for.facts` | A `for` over an iterator keeps no facts of its own |
| `perm.tuple` | Tuples of permissions are needed shared only |
| `ops.using.order` | Exits and drops interleaved in reverse order of declaration |
| `ops.using.key` | The key named by a tuple pattern, `using (k, name) = e;` |
| `life.lend` | `lend` and `lend_mut` trusted rather than written with one-field views; the rule *Lend held* is stated in words |
| `gen.trait.assoc-bound` | A bound on an associated type of a trait built on |
| `gen.derive.shape` | The shape types and the view of a value as its shape |
| `const.expr` | What a constant's initializer may contain |
| `core.ctx.own.cell` | An initialized cell is the home of what its value holds |
| `core.check.drop-def` | A destructor is checked as taking `self` by value |
| `core.check.accessor.pass` | Returning a yielded place passes the access to the caller |
| `values.alias.exclusive` | The root of a `&mut` alias is unreadable in logical code too |
| `logic.eq.use` | Equalities are used through `sym`, `trans`, `congr`, `subst`; a hole does not rewrite |
| `logic.match.refine` | A `match` on a logical variable replaces it in the goal and in the facts in scope |
| `logic.rewrite.compare` | The order of evaluation and replacement when comparing under active rewrites |
| `logic.unreachable` | Callable from runtime code |
| `fn.contract.return` | An explicit proof for a `gives` entry is attached to the returned expression with `#` |
| `ops.checked.elide` | Dropping overflow checks that `linear` proves dead |
| `ops.result-facts` | Built-in operators give facts about their results |
| `ops.index` | The shape of `Index`: a permission parameter and a logic member for the bound |
| `ops.for.kept` | A `for` keeps no fact about its loop variable (pending O-1) |
| `mem.lend.slice` | `with_raw` for slices |
| `mem.inline.forget` | `forget_empty` for unions other than `Slot`. For arrays of slots it is [a trusted function of `std`](../design/decisions/forget-empty-is-trusted.md) |
| `core.*`, `elab.*` | Chapters 13 and 14 are a first statement of the core and the elaboration. The checking rules are given for the main forms, not all; the soundness statement is unproved |
| `mem.abandon` | The argument that leaving out the read is sound has not been written against the memory model |
| `mem.containers.release` | `Book<a>` and the block-counting convention are named, not defined |
| `life.rules` | The eleven rules are named and described; their exact signatures are not written |

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, type-checking review (T8)

Confirmed `fn.accessor.one` and `values.alias.tuple` with the checked
restoration requirements in [type-checking-choices](type-checking-choices.md).
Accessor results remain places; the parent hold ends only after all views
and nested holds are restored and the parent's requirements are met.
Removed these two rules from the undecided list. Implementation remains
deferred with the rest of the type-checking section; the other entries
remain open.

### 2026-12-01, owner, type-checking review (T9)

Confirmed `values.match.assign` as recorded in
[type-checking-choices](type-checking-choices.md): an arm with no pattern
bindings may replace the matched place under ordinary assignment and
ownership rules. Named pattern borrows remain lexical, even when unused;
the rule does not adopt non-lexical lifetime analysis. Removed this rule
from the undecided list. Implementation remains deferred.

### 2026-12-01, owner, type-checking review (T10)

Confirmed `types.param.logical` as recorded in
[type-checking-choices](type-checking-choices.md): user-defined logical
structs made opaque by privacy qualify, and arguments remain variables or
named constants. Logical indices are erased and do not themselves confer
freshness. Removed this rule from the undecided list. Implementation
remains deferred.

### 2026-12-01, owner, type-checking review (T11)

Confirmed `values.modes.operators` as recorded in
[type-checking-choices](type-checking-choices.md): comparisons borrow;
arithmetic takes operands by value with the ordinary `Copy`/move behavior.
Removed this rule from the undecided list. No additional operator
overloading or implicit cloning is introduced; implementation is deferred.

### 2026-12-13, owner, RFC 0055

Confirmed `logic.unreachable.logic` by accepting RFC 0055: in logical code,
`unreachable(p)` is the empty match on `p` at the expected type. Removed
this rule from the undecided list.

# RFC 0086: A rewrite takes its proof after `by`

- **Status:** superseded
- **Superseded by:** RFC 0120
- **Issue:** issues/rewrite-proof-keyword.md
- **Supersedes:** none

## Summary

A `rewrite` statement takes its proof after `by`, as every other proof
slot does, instead of after `using`:

```
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);   // was: using
```

After this RFC, `by` always introduces a proof and `using` always enters a
scope (`ops.using`, RFC 0030). The proof after a rewrite's `by` has the
form of RFC 0036's `e by p` (`ops.by`): a postfix proof, `_`, `compute` or
`linear`. The old spelling, `rewrite t => u using p;`, becomes a syntax
error, P0017, whose fix-it writes `by`. There is no period in which both
are accepted. P0017 is the parser's existing code for a spelling Proverb no
longer has (`interface`, `import`); the owner chose it over a new code on
2026-12-19, while the build began.

Accepting this RFC changes the accepted rule `logic.rewrite` (RFC 0080), the
statement production of `syntax.stmt` and the `by` line of
`syntax.lex.contextual` (RFC 0028, as RFC 0036 amended it). It adds one rule,
`logic.rewrite.by`. It changes no meaning: a rewrite needs the same
proof of the same proposition, and is checked and applied exactly as
`logic.rewrite.compare` says.

The owner decided two questions before drafting (R1, R2 in
`issues/rewrite-proof-keyword.md`). Nothing here has been run. The
examples are paper examples until the parser is built; the counts below
come from a scan of `main` at d86e2f6.

## Motivation

`by` introduces a proof in three places today:

```
prove!(j < n) by linear;                  // logic.prove
let s = a + b by fits;                    // ops.by, RFC 0036
(xs[i] by h) = v;                         // ops.by.place
```

A rewrite is the one statement whose proof slot is spelled differently:

```
rewrite State::join(State::Conflict, State::Ended)
    => State::Conflict
    using State::conflict_left(State::Ended);
```

`using` also has a meaning of its own, unrelated to proofs: it enters a
scope, holding a place for a block (`ops.using`, and RFC 0030's `using`
blocks). A reader, or an agent generating code, who meets `using` must
work out from what comes before it whether it starts a scope or names a
proof. With this RFC, the keyword alone says which: `by p` is a proof,
`using` is a scope.

## Design

### The form

```
rewrite t => u;            // the proof is a hole (logic.hole)
rewrite t => u by p;       // p proves t === u (or t <==> u)
rewrite t => u by _;       // the same as no `by`
rewrite t => u by compute; // one named procedure
rewrite t => u by linear;
```

`p` is what RFC 0036 allows after `by` (`ops.by`): a postfix expression (a
name, a path, a field or tuple projection, a call or method call, or
something in parentheses or braces) whose value is a proof, `_`, or the
name of one procedure. A call's `#` entries in `p` belong to that call.
After `p` comes `;`.

`prove!(P)`, `prove(P)` and `unfold!(t)` are primary expressions, so each
is a postfix proof, like a call. RFC 0036's list of postfix forms does not
name them; this RFC states it for every `by`, as a clarification of
`ops.by`. Most existing rewrite proofs have this form: of the 2,449 on
`main`, 2,043 are `prove!(X === unfold!(X))`.

```
rewrite (a <= b) => p by e;
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);
rewrite x => y by h.sym();
rewrite m => Some(x) by h;
rewrite f(a) => g(a) by { let k = lem(a); trans(k, other(a)) };
rewrite t => u by (prove!(t === u) by h);      // parentheses: one `by` per proof slot
```

### Whose `by` it is

`by` written after the right side `u` of a rewrite, outside any bracket,
is the rewrite's. Nothing inside `u` takes it:

- the outermost operation of `u` (`ops.by.target`): `rewrite c => a + b by h;`
  is never `a + b by h`;
- a construct whose last part is an open expression: a `prove!` (its own
  proof slot), the body of a `forall` or `exists`, the body of a closure,
  the end of a range. `rewrite p => forall |i: Nat| q(i) by h;` gives `h`
  to the rewrite, not to the quantifier's body.

An operation inside `u` that takes its own proof is written in parentheses
with its `by`, as in the head of an `if` (`ops.by.where`). The left side
`t` is the same: `t by q` is in parentheses, because only `;`, `,` or a
closing bracket may follow a proof (`ops.by.where`, P0021), and `=>` is
none of them.

The proof `p` is postfix, so a `prove!` that is the proof does not take a
second `by` either: `by prove!(P) by h` is a `by` after `e by p`, P0021
(`ops.by.where`). That is RFC 0036's rule, since its amendment of
`logic.prove` makes `prove!`'s `by` an ordinary proof slot. Today's Rust
parser is wider: it reads `prove!(P) by e` with any expression after `by`
(`exprs.rs`, `expr_bp(0)`), so `by prove!(P) by h` parses as one proof
with no error. The build of this RFC brings that parse to RFC 0036's rule
in the two places this RFC uses: a `prove!` that is a postfix proof, and
one at the end of a rewrite's side.

```
rewrite c => a + b by h;                 // h proves c === a + b
rewrite t => (prove!(P) by q) by h;      // q proves P; h proves the rewrite
rewrite t => prove!(P) by q by h;        // error P0021: a second `by`
rewrite p => forall |i: Nat| q(i) by h;  // h proves the rewrite
rewrite t by q => u;                     // error P0021: `=>` after a proof
```

In practice a rewrite's sides are logical terms, and the only operation
in a logical term that takes a proof is `prove!` (`ops.by.ops`: logical
arithmetic has no obligation). So the rule matters for `prove!` inside a
side, and it removes the question for every other operation.

### The old spelling

`using` after the right side of a rewrite is an error, P0017, reported by
the parser. Its fix-it replaces `using` with `by`. To recover, the parser
reads the proof after `using` as any expression, as it does today, so the
statement gets no second error (one mistake, one error). When that proof
is not of the form of `ops.by`, the fix-it also puts it in parentheses
(`using a && b` becomes `by (a && b)`), so the fixed statement parses.

```
rewrite (a <= b) => p using e;   //~ error[P0017]: a rewrite takes its proof after `by`
```

`using` stays a reserved keyword; only its place after a rewrite goes.

### Lexing

`by` stays a contextual word (`syntax.lex.contextual`). It is the proof
keyword after an expression in the positions of `ops.by.where`, and,
from this RFC, after the right side of a rewrite. A rewrite whose right
side is a name `by` (`rewrite t => by;`) still parses that name, because
`by` at the start of an expression is a name.

## Rules

| Rule | Examples |
|---|---|
| `logic.rewrite.by` | `litmus-packages/rewrite-by/proof-after-by.accept.json`, `litmus-packages/rewrite-by/proof-after-by-hole.accept.json`, `litmus-packages/rewrite-by/proof-after-by-procedure.accept.json`, `litmus-packages/rewrite-by/proof-after-by-is-the-rewrites.accept.json`, `litmus-packages/rewrite-by/proof-after-by-quantifier.accept.json`, `litmus-packages/rewrite-by/proof-after-by-parenthesized-prove.accept.json`, `litmus-packages/rewrite-by/proof-after-using.reject.json`, `litmus-packages/rewrite-by/proof-after-by-second-by.reject.json`, `litmus-packages/rewrite-by/proof-on-left-side.reject.json` |
| `logic.rewrite` | `litmus-packages/rewrite-by/proof-after-by.accept.json`, `litmus-packages/rewrite-by/proof-after-using.reject.json` |
| `syntax.stmt` | `litmus-packages/rewrite-by/proof-after-by.accept.json`, `litmus-packages/rewrite-by/proof-after-using.reject.json` |
| `syntax.lex.contextual` | `litmus-packages/rewrite-by/by-as-a-name.accept.json`, `litmus-packages/rewrite-by/proof-after-by.accept.json` |
| `logic.matches.use` | `litmus-packages/logical-matches/from-sameness-explicit.accept.json`, `litmus-packages/logical-matches/from-sameness.accept.json` |
| `gen.std.exact-equiv.helper` | `litmus/gen-exact-equiv/rewrite-helper.accept.prvb`, `litmus/gen-exact-equiv/helper-needs-exact.reject.prvb` |

`syntax.lex.contextual` has no rejected example of its own: it decides
only whether `by` is a name or the keyword, and a `by` in the wrong place
is rejected by `ops.by.where` (P0021), as `proof-after-by-second-by` and
`proof-on-left-side` show. The last five rows are rules this RFC amends; the last two only in the
spelling of a rewrite their text shows (chapters 39 and 84) (chapter 86, Amended
rules). This RFC depends on RFC 0036 (accepted): it uses `ops.by`'s proof form and
`ops.by.where`, and amends `syntax.lex.contextual` as RFC 0036 amended
it. `logic.prove`'s current text in chapter 5 ("`by` is written only after
`prove!(...)`") is replaced by RFC 0036's amendment when that lands; until
then the two chapters disagree, as they already do for `e by p`.

The cases are package cases because today's parser reads both
`rewrite t => u by p;` (as `u by p`) and `rewrite t => u using p;`, so
single-file examples would be checked against the wrong parse. The two
rejections are the parser's, P0017 and P0021; they gain `"stage": "syntax"`
in the build PR, once the parser reports them. Until then no case's
verdict has run. In the `linear`, is-the-rewrites and quantifier cases the
final hole would hold without the rewrite too; those cases test the
parse, which is what the rule is about.

The amended `logic.rewrite` keeps its examples, which this RFC migrates
on acceptance (below): every one that gives a proof spells it `by`.

## The migration

The build PR that implements this RFC rewrites every `rewrite .. using p;`
to `rewrite .. by p;`, mechanically, in the same change that makes the
parser reject `using`. A scan of `main` at d86e2f6 found, in `.prvb`
files:

| Rewrites | Count |
|---|---|
| With a proof after `using` | 2,449 |
| ... of which already of the form of `ops.by` (postfix or `_`) | 2,449 |
| Without a proof (a hole; unchanged) | 73 |

By directory, about 1,900 of them are in `litmus/`, 300 in `std/`, 180
in `.prvb` compiler tests and fixtures, and 50 in `examples/`. Beyond
`.prvb` files, about 52 lines of Proverb embedded in `.rs` tests and 42 in
litmus-packages `.json` cases also change. Three proofs in the
elaborator's `.rs` tests are `prove!(..) by compute` with their own `by`,
so they gain parentheses (`by (prove!(n === n) by compute)`); every other
proof is already of the form of `ops.by`. Archived chapter 13 programs keep
their bytes: the tests that read them apply the same fix-it first. Proofs
written across lines keep their line break, before `by`.

Which change edits what, since a build PR may not touch `spec/` or
`design/`:

| Change | Edits |
|---|---|
| Acceptance (design) | `spec/05-logic.md` (`logic.rewrite` and its examples, joined by `logic.rewrite.by`), `spec/30-proposed-surface-grammar.md` line 315, `spec/39-proposed-logical-matches.md` line 64, `spec/84-proposed-exact-equivalence.md` line 89, chapter 22's mention, open `issues/*` that show the old form, `CHANGELOG.md`, chapter 86 removed |
| Build | Rust parser, Lean reference parser, formatter (a break before `by`, with a test on each side of it), `compiler/crates/syntax/GRAMMAR.md` (lines 157 and 514), `compiler/crates/elab/ELABORATION.md`, the message at `compiler/crates/types/src/check.rs` that says "`using` gives a proof", the P0312 page's checked examples, the P0017 page (no longer planned), every `.prvb`, `.rs` and `.json` source above, std included, and `"stage": "syntax"` on the two parser rejections |

`DECISIONS.md`, dated issue log entries and accepted RFCs, including RFC
0039, are records and keep `using`.

Rule 3 of AGENTS.md protects decided examples from changes to their
programs. The migration changes only the keyword in those programs, at the
owner's request; each example's question, outcome, expected error and
`run` lines stay as they are, and the PR description lists the files.
The `CHANGELOG.md` entry records the change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | None in meaning: the same proposition is proved, and a rewrite is applied as before. A rewrite gains `by compute` and `by linear`, which name one of the procedures a hole would try anyway |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | None; the syntax tree keeps one `RewriteStmt` node, with `by` in place of `using` |
| C interoperability | None |
| Diagnostics | P0017 (the parser's code for a spelling Proverb no longer has), with a fix-it. P0021 covers a `by` after a rewrite's proof and a proof on the left side. After the build, no message uses `using` for a proof (the one in `types/src/check.rs` changes with it) |
| Trust model and Lean model | None in the core. The Lean reference parser (`lean/Reference/Parse/Grammar.lean`) changes with the Rust one, and the parse comparison checks that they agree |

`ops.using` and RFC 0030's `using` blocks are untouched. A `using` block
cannot stand in a rewrite's side, which is a term, so the two never meet
in one statement.

## Alternatives

**Keep `using`.** No migration, but `using` keeps two unrelated meanings,
and the one proof slot that is not `by` stays the exception a reader has
to learn.

**Accept both for a period, with a warning on `using`** (R1 (b)). Two
spellings of one statement live side by side, every tool handles both,
and a second change removes one. There are no users outside this
repository, and the migration is one mechanical change, so the owner chose
the hard switch, as RFC 0017 did for `struct X(a, b)`, which became an
error with a fix that writes `perm`.

**Any expression after `by`, as `using` takes today** (R2 (b)). A
rewrite's slot would read differently from the one on an operation. No
existing rewrite needs it: every proof on `main` already has the narrower
form.

**`rewrite t => u` as an operation, `prove!`-style.** Writing the proof
slot as `ops.by` on a rewrite expression would make it an operation with
an obligation. It would change what a rewrite is (a statement whose effect
lasts to the end of the block), for no gain over a statement keyword.

## Prior art

Lean 4 writes `rw [h]` and `h ▸ e`, and introduces a proof term with `by`
for a tactic block. Dafny attaches a proof to a statement or a calculation
step with `{ ... }` hints. Both keep one keyword per meaning; neither has
a keyword shared between proofs and scopes.

## Unresolved questions

None. R1 and R2 were decided by the owner on 2026-12-19
(`issues/rewrite-proof-keyword.md`).

Implementation sequence, after acceptance:

1. A design change records the acceptance and makes every spec edit in
   the table above.
2. One build PR: the Rust parser (`rewrite`'s right side parsed with `by`
   reserved for the statement, also against `prove!`, quantifier and
   closure bodies and range ends; a `prove!` proof that is postfix; P0017
   with its fix-it), the Lean reference
   parser, the formatter's break before `by`, `GRAMMAR.md`, a section on the P0017 page, and the migration of every `.prvb` and test
   source, std included. Verified by `cargo test -p proverb-syntax -p
   proverb-fmt`, the parse comparison against Lean, the litmus marks test,
   and the full workspace tests, which must pass unchanged except for the
   keyword.

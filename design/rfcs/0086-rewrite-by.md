# RFC 0086: A rewrite takes its proof after `by`

- **Status:** draft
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
error, P0024, whose fix-it writes `by`. There is no period in which both
are accepted.

Accepting this RFC changes the accepted rule `logic.rewrite` (RFC 0080) and
the statement production of `syntax.stmt` (RFC 0028). It adds one rule,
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

```
rewrite (a <= b) => p by e;
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);
rewrite x => y by h.sym();
rewrite m => Some(x) by h;
rewrite f(a) => g(a) by { let k = lem(a); trans(k, other(a)) };
rewrite t => u by (prove!(t === u) by h);      // parentheses: one `by` per proof slot
```

### Whose `by` it is

`by` written after the right side `u` of a rewrite is the rewrite's. It is
never read as `u by p` for the outermost operation of `u`
(`ops.by.target`). An operation inside `u` that takes its own proof is
written in parentheses with its `by`, as in the head of an `if`
(`ops.by.where`). The left side `t` is the same: `t by q` is in
parentheses, because only `;`, `,` or a closing bracket may follow a proof
(`ops.by.where`, P0021), and `=>` is none of them.

```
rewrite c => a + b by h;                 // h proves c === a + b
rewrite t => (prove!(P) by q) by h;      // q proves P; h proves the rewrite
rewrite t => prove!(P) by q by h;        // error P0021: a second `by`
```

In practice a rewrite's sides are logical terms, and the only operation
in a logical term that takes a proof is `prove!` (`ops.by.ops`: logical
arithmetic has no obligation). So the rule matters for `prove!` inside a
side, and it removes the question for every other operation.

### The old spelling

`using` after the right side of a rewrite is an error, P0024, reported by
the parser. Its fix-it replaces `using` with `by`. After reporting it, the
parser reads the rest as if `by` had been written, so the statement gets
no second error (one mistake, one error). A proof after `using` that is
not of the form of `ops.by` gets P0024 alone, with a help line saying that
after `by` it needs parentheses.

```
rewrite (a <= b) => p using e;   //~ error[P0024]: a rewrite takes its proof after `by`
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
| `logic.rewrite.by` | `litmus-packages/rewrite-by/proof-after-by.accept.json`, `litmus-packages/rewrite-by/proof-after-by-procedure.accept.json`, `litmus-packages/rewrite-by/proof-after-by-is-the-rewrites.accept.json`, `litmus-packages/rewrite-by/proof-after-by-parenthesized-prove.accept.json`, `litmus-packages/rewrite-by/proof-after-using.reject.json`, `litmus-packages/rewrite-by/proof-after-by-second-by.reject.json` |

The cases are package cases because today's parser reads both
`rewrite t => u by p;` (as `u by p`) and `rewrite t => u using p;`, so
single-file examples would be checked against the wrong parse. The two
rejections are the parser's, P0024 and P0021; they gain `"stage": "syntax"`
in the build PR, once the parser reports them. Until then no case's
verdict has run.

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

By directory, about 1,900 of the lines are in `litmus/`, 300 in `std/`,
230 in compiler tests and fixtures, 50 in `examples/`, and a few in spec
text, RFC 0039's chapter, diagnostics pages and spikes. No proof needs
parentheses added. Proofs that are written across lines keep their line
break, before `by`.

Rule 3 of AGENTS.md protects decided examples from changes to their
programs. The migration changes only the keyword in those programs, at the
owner's request; each example's question, outcome, expected error and
`run` lines stay as they are, and the PR description lists the files.
Accepted RFCs are immutable and keep `using` in their text; the
`CHANGELOG.md` entry records the change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | None in meaning: the same proposition is proved, and a rewrite is applied as before. A rewrite gains `by compute` and `by linear`, which name one of the procedures a hole would try anyway |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | None; the syntax tree keeps one `RewriteStmt` node, with `by` in place of `using` |
| C interoperability | None |
| Diagnostics | New P0024 (parser), with a fix-it. P0021 covers a `by` after a rewrite's proof. No message uses `using` for a proof any more |
| Trust model and Lean model | None in the core. The Lean reference parser (`lean/Reference/Parse/Grammar.lean`) changes with the Rust one, and the parse comparison checks that they agree |

`ops.using` and RFC 0030's `using` blocks are untouched. RFC 0039's text
(`rewrite m => Some(x) using h;`) and chapter 22's mention of a rewrite
follow the migration.

The Rust parser today reads a `prove!(P) by e` proof as any expression
(`exprs.rs`, `expr_bp(0)`), wider than the amendment RFC 0036 made to
`logic.prove`. This RFC does not depend on that difference and does not
change it; it is noted for the build of RFC 0036.

## Alternatives

**Keep `using`.** No migration, but `using` keeps two unrelated meanings,
and the one proof slot that is not `by` stays the exception a reader has
to learn.

**Accept both for a period, with a warning on `using`** (R1 (b)). Two
spellings of one statement live side by side, every tool handles both,
and a second change removes one. There are no users outside this
repository, and the migration is one mechanical change, so the owner chose
the hard switch, as for `struct X(a, b)` to `perm` (no alias).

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

1. A design change records the acceptance: `logic.rewrite.by` and the
   amended `logic.rewrite` and `syntax.stmt` move into chapters 5 and 30,
   and the changelog gains an entry.
2. One build PR: the Rust parser (`rewrite`'s right side parsed with `by`
   reserved for the statement, P0024 with its fix-it), the Lean reference
   parser, the formatter's break before `by`, `GRAMMAR.md`, the P0024 page
   (planned until then), and the migration of every `.prvb` and test
   source, std included. Verified by `cargo test -p proverb-syntax -p
   proverb-fmt`, the parse comparison against Lean, the litmus marks test,
   and the full workspace tests, which must pass unchanged except for the
   keyword.

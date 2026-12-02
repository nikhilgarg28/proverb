# Working on Proverb

Proverb is a small systems language with proofs. This file is the map, the
rules and the commands. Read it in full; read other files only as the task
needs them.

## Language design priorities

Proverb is a language for AI agents. Extra source boilerplate is acceptable;
source brevity is not the main goal. Evaluate language and implementation
choices against these priorities:

- Fast runtime execution.
- Fast compilation.
- Strong guarantees available from signatures.

Convenience features should justify their cost against these priorities.
Explicit syntax is a good trade when it makes checking simpler or contracts
clearer. These priorities guide decisions; they do not replace accepted
language rules or authorize agents to settle open semantics.

## The map

| Path | What it holds | Authority |
|---|---|---|
| [spec/](spec/README.md) | The language, as rules with identifiers | Normative |
| [design/](design/README.md) | Design records: proposals and the reasons for each decision | Binding once accepted |
| [design/rfcs/](design/rfcs/README.md) | Numbered RFCs for new changes, with rule/example traceability | Binding once accepted |
| [design/TRUST.md](design/TRUST.md) | What must be trusted for a checked program to mean what it says | Normative |
| [DECISIONS.md](DECISIONS.md) | The reason for each choice in the initial design | A record |
| [CHANGELOG.md](CHANGELOG.md) | What changed in the specification, and what it was before | A record |
| [litmus/](litmus/README.md) | Programs that must be accepted, must be rejected, or are open questions | Decided outcomes are normative |
| `litmus-core/` | The same for programs written in the core, exported from the model | Generated; do not edit |
| [issues/](issues/README.md) | Questions for the owner, design work, tasks and soundness problems | A record. A decision closes only when the owner decides |
| [QUESTIONS.md](QUESTIONS.md) | Every open question for the owner, from `issues/` | Generated; do not edit |
| [diagnostics/](diagnostics/README.md) | One page per error code | Describes the compiler |
| [lean/](lean/LOG.md) | The Lean model of the core: checker, interpreter, proofs | The reference for the core's rules |
| `compiler/` | The compiler, and `xtask` | Implements the specification |
| [std/](std/README.md) | The standard library, in Proverb | Implements the specification; generated files come from templates |
| [examples/](examples/README.md) | Larger programs from the design studies | Illustration; none has been run |
| [spikes/](spikes/README.md) | Throwaway experiments | None |

Before editing files in a directory, read its README.

## Read only what the task needs

Start from `cargo xtask context <rule-id>` for each rule the task cites. It
prints the rule, the examples on either side of it, the open issues about
it and where the model and the compiler stand on it.

## The three artifacts

| | Role |
|---|---|
| The specification | What is intended |
| The Lean model | The precise version of the core's rules; the reference when the others disagree about a core program |
| The compiler | The only thing that reads source text, so the only test of elaboration |

A feature goes into the model first, with litmus and random tests, then
into the compiler. When the three disagree, none wins: raise a `decision`
issue. The usual cause is that the specification was vague or wrong.

## Every pull request is one of three kinds

- **Design**: design records, rules, litmus examples, the trust model. No
  compiler code.
- **Build**: compiler or model code and tests that implement accepted
  rules. Never changes the specification, the records or the trust model.
- **Review**: no commits; comments only.

Tooling, documentation and process changes that change no meaning are
ordinary pull requests. Any kind may add, extend and close issues.
`cargo xtask pr-check` rejects a branch that changes both the design
(`spec/`, `design/`) and `compiler/` or `lean/`.

## Rules

1. **Only the owner decides what Proverb means.** When you meet a question
   the specification and the accepted records do not answer, do not choose
   the convenient answer. Add a `decision` issue that states the question,
   what it blocks and the options, add an `.open` example if one helps, and
   stop that part of the work. Where work cannot stop (a parser has to
   parse something), make the least committal choice, say so in the issue,
   and go on. Every question for the owner is such an issue, never only a
   line in a pull request's description: [QUESTIONS.md](QUESTIONS.md)
   lists them all, and is regenerated with `cargo xtask questions` in the
   same pull request.
2. **A design record binds only once accepted.** Write new ones as
   numbered RFCs under `design/rfcs/`, following its README and template.
   Use `draft` while writing/reviewing and `proposed` when ready. Set one
   to `accepted` or `rejected` only when the owner has decided and asked
   you to record it. Existing unnumbered records keep their authority.
3. **Do not weaken decided expectations.** Do not change a decided
   example's outcome, program, expected error or `run` line, delete one, or
   remove a rule, unless the owner asked for it. Do not delete or rename an
   issue or change what its log says. A pull request that does any of this
   says so and why in its description; `pr-check` reports each one.
4. **Every rule has examples.** A rule needs a decided example that cites
   it, and a rule about what is allowed needs an accepted and a rejected
   example on either side of its line. A rejected example is rejected by
   the rule it cites and by nothing else.
5. **No new trust without an accepted record.** Do not add a trusted
   function, an assumption or an unchecked shortcut unless an accepted
   record names it in the trust model.
6. **Do not merge, and do not push to `main`.** Open a pull request from a
   branch; the owner merges. Work that builds on an unmerged pull request
   is a branch on top of that one's, opened against `main`; say in its
   description which pull requests must be merged before it. The owner
   merges in that order, by any of GitHub's three methods, and the
   [restack workflow](.github/workflows/restack.yml) then moves every
   stacked branch onto `main`. So the branches are rewritten after each
   merge: fetch, and reset a local branch to its remote before adding
   commits to it.
7. **Report what actually happened.** Say which commands ran and what they
   printed, what failed and what was skipped. Never describe unchecked code
   as checked, or a test that cannot fail as a test.
8. **Check that tests can fail.** Weaken the rule a test is for and see
   that the test notices.
9. **Spikes stay spikes.** Nothing outside `spikes/` depends on one.

## Diagnostics

Error quality is a first-class requirement. The standard is the Rust
compiler's, and the aim is to beat it wherever a proof or a permission is
involved. Read [design/diagnostics.md](design/diagnostics.md) before
writing or changing any message. In short:

- say what is wrong, where, why the compiler believes it, and what to do;
- use only names the programmer wrote, never core syntax or invented names;
- for a proof that cannot be found, show the goal, the relevant facts and
  the gap;
- one mistake, one error;
- every diagnostic has a test of its rendered text and a page for its code;
- a rejection by the core checker is the compiler's bug and says so.

## Compile time

Compile time is a first-class requirement: much faster than equivalent Rust,
comparable to C and Go. Read [design/performance.md](design/performance.md)
before adding a stage or a data structure to the compiler. In short: the
item is the unit of parallel work, nothing unchanged is recomputed, terms
and types are interned, state is not copied, and every stage is in the
compile-time log.

A change to a measured stage is measured: run `cargo xtask bench --record`
before it and after it on the same machine, and say in the pull request
what the two lines show ([perf/README.md](perf/README.md)). Continuous
integration runs `cargo xtask bench-gate` on every pull request and fails
if the core checker executes over 5% more instructions than the base
does; a pull request that is meant to cost more carries the label
`compile-time-change` and says why.

## Writing

- Documents are canonical. They describe the language as it is, not how it
  got there. Normative rules do not compare other projects; an RFC's
  Prior art and Alternatives sections may do so. History goes in
  `CHANGELOG.md` and in the logs of issues.
- A rule is `r[rule.id]` on its own line, followed by a paragraph that says
  one thing an example could show to be false. Identifiers are permanent
  from the first alpha. Before it an RFC may rename them, listing each old
  identifier beside its new one.
  Text no example could test is explanation and has no marker.
- Prefer what is explicit to what is implicit, and a library to a language
  feature.

## Commands

```sh
cd compiler
cargo xtask check                 # every repository check; run before each pull request
cargo xtask context <rule-id>     # one rule with its examples and issues; a prefix lists every rule under it
cargo xtask coverage              # rules without examples, examples without error lines
cargo xtask questions             # rewrite QUESTIONS.md from the open issues; check fails if it is stale
cargo xtask rfcs                  # numbered RFCs and their decision status
cargo xtask std                   # rewrite std/prim's integer files from int.template; check fails if they are stale
cargo xtask pr-check --base origin/main
cargo xtask diff-core             # the core checker against the Lean checker (needs `lake build export`)
cargo xtask diff-run --fuzz 200    # C (sanitized) and Cranelift against Lean (needs exporter and a C compiler)
cargo xtask check-core <file>     # the core checker on one serialized program
cargo xtask lean-compare resolve  # name resolution against its Lean reference (needs `lake build reference`); --only <text>, --verbose
cargo xtask lean-compare types    # type checking against its Lean reference, likewise
cargo run -p proverb-driver -- parse <file>..   # `proverb parse`: syntax errors; --tree prints the tree, --json the errors
cargo run -p proverb-driver -- resolve <dir>..  # `proverb resolve`: name errors in packages; --names prints what each name refers to
cargo run -p proverb-driver -- check <dir>..    # check source through core/IR; --executable also validates main
cargo run -p proverb-driver -- typecheck <dir>.. # name/type-only check; --types prints local types
cargo run -p proverb-driver -- build <dir> --timings # dev executable; --profile release, --backend c|cranelift
cargo run -p proverb-driver -- run <dir>        # build and execute; forward process status
cargo run -p proverb-driver -- elab <dir>..     # `proverb elab`: translate packages to the core and check it; --core prints the core
cargo run -p proverb-driver -- typecheck --std ../std   # the standard library on disk, alone; with <dir>.. it replaces the built-in one
cargo run -p proverb-driver -- explain P0014    # `proverb explain`: the page of an error code
cargo run -p proverb-driver -- erase <core.json>  # checked core to runtime IR, printed as JSON
cargo run -p proverb-driver -- emit-c <core.json> # checked core to C11 with approved foreign entries
cargo run -p proverb-driver -- emit-header <core.json> # approved public C interface
BLESS=1 cargo test -p proverb-syntax            # re-record tests/ui/*.stderr; read the difference before committing it
BLESS=1 cargo test -p proverb-resolve           # re-record tests/ui/*/errors.txt, names.txt and tests/litmus.txt; likewise
BLESS=1 cargo test -p proverb-types             # re-record tests/ui/*/errors.txt, types.txt and tests/litmus.txt; likewise
BLESS=1 cargo test -p proverb-elab              # re-record tests/ui/*/result.txt, core.json and tests/litmus.txt; likewise
BLESS=1 cargo test -p proverb-testkit --test litmus_marks  # re-record what happens to each litmus error mark; likewise
cargo xtask bench                 # time the core checker; --record --note "<what changed>" adds a line to perf/log.jsonl
cargo xtask bench-backends --record # backend pipeline including C compilation/linking
cargo xtask bench-gate --base origin/main   # instructions the core checker executes, against a base (needs valgrind)
cargo test --workspace
cargo fmt --all && cargo clippy --workspace --all-targets -- -D warnings

cd lean && lake build litmus && ./.lake/build/bin/litmus    # Lean 4.36.0, no dependencies
```

## Playbooks

Step-by-step instructions for recurring work are in
[.claude/skills/](.claude/skills/). They are plain Markdown and apply to
any agent: [litmus](.claude/skills/litmus/SKILL.md),
[design-record](.claude/skills/design-record/SKILL.md),
[rfc](.claude/skills/rfc/SKILL.md),
[implement](.claude/skills/implement/SKILL.md),
[review](.claude/skills/review/SKILL.md),
[decision-brief](.claude/skills/decision-brief/SKILL.md).

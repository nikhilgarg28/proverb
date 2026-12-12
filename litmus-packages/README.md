# Package litmus cases

These cases describe virtual package trees, including single-package RFC
examples whose new syntax is not implemented yet. They supplement
single-source [litmus](../litmus/README.md).
The repository checker (`cargo xtask check`) validates each fixture and
parses supported source. The driver's `package_cases` test builds every
decided case that has a `Proverb.toml`, with `proverb check --offline` in its
entry package, and compares the verdict with [`pending.txt`](pending.txt)
(see below). Cases with an `unparsed` source and cases written for a
package layout without `Proverb.toml` are not built.

## Format

A case is `litmus-packages/<topic>/<name>.<accept|reject|open>.json`.

```json
{
  "question": "Does the public result expose the dependency?",
  "spec": ["topic.rule"],
  "rfc": "0001",
  "entry": "app",
  "files": {
    "app/proverb.toml": "manifest text specified by the RFC",
    "app/main.prvb": "fn main() {}\n"
  }
}
```

- `question` asks one question; `spec` lists the rule IDs it tests.
- `rfc` identifies the proposal that introduced the case. The RFC lists
  the case in its Rules table. Its status determines whether this is a
  proposed or decided outcome.
- `entry` names the package directory the future runner checks.
- `files` is a virtual tree. Paths are relative, with `/` separators and
  no empty, `.` or `..` components. All contents are strings. Every source
  ending in `.prvb` must parse unless explicitly marked below. Files are
  not written or executed by `check`.
- A rejected case adds `"error": {"path": "app/main.prvb", "contains":
  "the diagnostic reason"}`. The path must be in `files`. It is rejected
  for this reason alone; remove the tested rule and the case should pass.
- A rejection that is the parser's adds `"stage": "syntax"` to `error`. The
  file `error.path` names must then fail to parse, and its first parser
  message must contain `error.contains`; `check` enforces both. It is the
  one source in a case that need not parse.
- An open case adds `"issue": "decision-name"`, naming a decision issue.
  It has no expected error.

The manifest filename and syntax in a case belong to its RFC, not to this
fixture format. A case is self-contained; it downloads no dependencies.
Do not add run results until a runner has observed them.

## Verdicts awaiting implementation

[`pending.txt`](pending.txt) lists the decided cases whose verdict the
compiler does not reach yet, one per line as `<topic>/<case>.json: <reason>`,
the reason naming the RFC whose build will reach it. A design pull request
that adds such a case lists it in the same pull request; `pr-check` treats
listing a case that is already on the base as an expectation change. The reason
also says what the compiler does now. The replay expects every listed case
to still miss its verdict and every other case to meet it, so the pull request that builds the rule must take the
case off the list. CI checks the proposal's package cases in every run,
design-only pull requests included.

## Syntax awaiting implementation

[RFC 0002](../design/rfcs/0002-try-blocks.md) adds an explicit paper-source
mechanism so a design PR can precede a parser implementation. A case may
include `"unparsed": {"app/main.prvb": "try block grammar awaits implementation"}`.
Each key must name a `.prvb` file in `files`, with a nonempty reason. The
RFC must describe the proposed syntax and list the case as usual. This is
not a syntax-error expectation: both accepted and rejected semantic cases
can await the same grammar. Review must check the source manually.

The checker attempts parsing and reports these sources as pending, never
as successful parser tests. Once a source parses, its `unparsed` entry is
an error and must be removed. Metadata, paths, provenance and expected-error
locations are always validated. The RFC's decision status and the parser's
implementation status are separate; acceptance does not claim syntax support.

`pr-check` reports deletion or changes to the files, entry, syntax status or error of
an existing accept/reject case as expectation changes. Question wording,
citations and JSON formatting may change without changing its meaning.

Eighteen manifest-backed cases in `logical-unfolding`, `rust-spellings` and
`type-numeric` also run in the compiler's `organization` integration suite.
The suite uses their explicit `Proverb.toml` and module roots. It checks the
diagnostic reason and file for rejections and stops at type checking for the
opaque logical-index example. Legacy cases with multiple files in the same
implicit module retain their historical layout. The child trait implementation
case also retains its original fixture pending support for its qualified logical
call. The replay suite covers the equivalent current visibility boundaries
for fields, inherent methods, private helpers and public signatures.

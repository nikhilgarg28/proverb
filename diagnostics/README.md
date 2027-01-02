# Error index

Every error the compiler reports has a code and a page here, `Pnnnn.md`,
saying what it means and how to fix it. `proverb explain Pnnnn` prints the
same page. What a diagnostic must contain is in
[design/diagnostics.md](../design/diagnostics.md). Codes below P0100 are the
parser's; P0100 to P0199 are name resolution's; P0200 to P0299 are type
checking's; P0300 to P0399 are elaboration's.
P0900 and P0901 report core/backend failures. P0902 reports an ineligible
executable entry, and P0903 reports build tool or filesystem failures.
P0904 reports invalid test declarations or selections. P0905 reports
missing or stale dependency trust approvals.

Warnings have codes of their own, `Wnnnn`, and pages beside the errors'
(RFC 0050, W1). A warning rejects nothing: the build succeeds unless it is
run with `--deny-warnings`. It is stored with the result it is about, so a
build that reuses the result reports it again. No attribute silences one.

## Source terms only

A diagnostic uses only names the programmer wrote
([design/diagnostics.md](../design/diagnostics.md)).
[banned-words.txt](banned-words.txt) lists words of the compiler's own
vocabulary: rule identifiers, the names of stages, core forms with no
source spelling, and the sigils of names the compiler invents.
`cargo xtask messages` (part of `cargo xtask check`) runs every rejected
litmus program through the stages and reads the text of each diagnostic
(message, labels, notes, help; not the program's own source) for them.
[known-leaks.txt](known-leaks.txt) lists the leaks of today; the check
fails on any other, and on a listed one that is gone, so the list only
shrinks. `cargo xtask messages --record` rewrites it.

## A page

A page for a diagnostic specific to Chapter 13 adds a line
`- **Pipeline:** Chapter 13` after the title. The example runner then
uses the same declaration checks, elaborator and growth rule as that path.
When a page's source examples use instructions for a particular architecture,
`- **Target:** x86_64-unknown-linux-gnu` after the title fixes their check target.

````markdown
# P0207: an integer that is not a value of its type

The number written is outside the range of the type it has: the type its
suffix gives it, the one its uses fix, or `i32` if nothing fixes one. The
message gives the range.

```proverb reject P0207
fn f() -> u8 { 300u8 }
```

Write a value of the type, or give the literal a wider type.

```proverb check
fn f() -> u16 { 300u16 }
```

Enforces: [types.primitive](../spec/02-types.md).
````

- The title is `# Pnnnn: <meaning>`.
- At least one `proverb reject Pnnnn` example shows the error, and each
  example that fixes it is `proverb check`. `cargo xtask check` runs every
  example through the stages that exist: a `reject` example must be
  reported with its page's code and no other, and a `check` example must
  be accepted. An example of more than one file starts each file with a
  line `// file: package/directory/name.prvb`.
- The page links the rules the error enforces. One rule may be enforced by
  several codes, and one code may enforce several rules.

The serialized-core commands use `core reject P0900`, `core reject P0901`
and `core check` fences containing a core JSON program instead of source.
`cargo xtask check` checks and lowers these examples through the C backend.

## Codes

A code is `P` and four digits. Codes are permanent and never reused; a code
no longer reported keeps its page with a `- **Status:** retired` line.

A code no stage reports yet is *planned*: its page has a
`- **Status:** planned` line, and the number is in the range of the stage
that will report it. A rejected litmus example names a planned code for an
error the compiler does not report yet, so every example says what it
expects from the day it is written. A planned page still shows the error
with a `proverb reject` example; `cargo xtask check` does not run a planned
page's examples, and reports a page still marked planned once a stage
reports its code. The stage that comes to report it removes the line and
makes its examples pass.
`cargo xtask check` requires a page for every code an example expects.

CLI pages use `cli reject Pnnnn` and `cli check` fences containing JSON with
`source` (written to `main.prvb`) and `args` (command arguments). Driver
integration tests execute every example and check its status and diagnostic
code. Run `cargo test -p proverb-driver` along with `cargo xtask check`.

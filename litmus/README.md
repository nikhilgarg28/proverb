# Litmus examples

A litmus example is a small program that pins down what the language means.
Each asks one question, and its file name gives the answer: the program must
be accepted, must be rejected, or the question is open. They are written
before a compiler can run them and become its tests once it can.

## Layout

```text
litmus/
  ops-using/
    early-return.accept.prvb
    key-escapes.reject.prvb
    nested-scope.open.prvb
```

A directory holds one topic: variants of one idea on either side of a line.
A file is `<name>.<outcome>.prvb`, with a lowercase, hyphenated name.

| Outcome | Meaning |
|---|---|
| `accept` | The program must be accepted, and must produce what its `run` lines give |
| `reject` | The program must be rejected, with each error its annotations give |
| `open` | Not decided. The file names the [issue](../issues/README.md) that will decide it |

`accept` and `reject` examples are *decided*. Changing a decided example's
outcome, its program, an expected error or a `run` line, or deleting it, is
an *expectation change* ([AGENTS.md](../AGENTS.md#rules)). Adding an
expectation, giving a code to an error that had only a reason, and editing
comments or the question are ordinary changes.

## Annotations

Annotations are line comments that start with `//~`.

```
//~ question: Is an index that may be out of bounds rejected?
//~ spec: ops.split

fn first(v: &Vec<u32>) -> u32 {
    v[0] //~ error[P0204]: cannot prove this index is in bounds
}
//~ if-run: reads past the end of `v`
```

```
//~ question: Does `v[0] += 1` change the first element and nothing else?
//~ spec: fn.accessor.yield

fn bump(v: &mut Vec<u32>) needs(@(v.len() > 0)) { v[0] += 1; }

//~ run: bump([10]) => [11]
```

| Annotation | Where | Meaning |
|---|---|---|
| `//~ question: <text>` | Header, required | The one question the example asks |
| `//~ spec: <id>, <id>` | Header; required when decided | The rules the example tests |
| `//~ issue: <name>` | Header; required when open | The issue that will decide it |
| `//~ error[Pnnnn]: <text>` | After code on a line | An error with this code must be reported on this line |
| `//~^ error[Pnnnn]: <text>` | Its own line | The same, for the line above; each `^` moves up one line |
| `//~ error: <reason>` | As above | An error with no code yet |
| `//~ run: <call> => <value>` | Its own line | The call must produce this value, or `=> abort` |
| `//~ if-run: <what happens>` | Its own line, rejected examples | What running the program anyway would do: what the rule prevents |

- An error's code must match exactly. The text need only appear in the
  message, so rewording a message does not change the language.
- Each `run` is checked on every executor there is: the model's
  interpreter, the compiled program, and any later backend.
- `..` stands for a body that does not matter to the answer.

## One reason

A rejected example is rejected by the rule it cites and by nothing else.
With that rule switched off in the checker, the example must be accepted.
An example that would still be rejected tests nothing.

## What passing means

A rejected example passes only when the compiler reports each expected
error. A message that a feature is not supported yet never satisfies one,
so a missing feature cannot pass as a soundness test. An example that uses
something not yet supported is reported as unsupported: neither passing nor
failing.

## Foreign publication examples

A publication rule may accept a Proverb declaration while forbidding a C
caller from naming it. Companion `.reject.c` files name their Proverb source
and the compilation or linking step that must fail. The C backend tests
compile that source into `library.h` and `library.o` and exercise the callers.
These are foreign-artifact tests, not rejected Proverb programs; the source
coverage report counts only `.prvb` examples.

## Package-operation examples

Package-operation examples use [packages/cases.toml](packages/README.md)
instead of `.prvb`: their inputs include manifests, dependency graphs, and
discovery responses. They state decided outcomes but have no executable
runner yet. Current source coverage does not count them; the implementation
task tracks artifact coverage and expectation-guard support.

## Core examples

`litmus-core/` holds programs written directly in the core, as serialized
core files, each with the verdict and run result the model gives. They are
exported from the Lean model (`lean/`) and are what the compiler's core
checker is first tested against.

## Checks

`cargo xtask check` validates names, annotations and citations: each decided
example cites a rule that exists, each open one an issue that exists, each
error code has a [page](../diagnostics/README.md), and no two examples of a
topic ask the same question. `cargo xtask coverage` lists the rules with no
example and the rejected examples with no error line.

Nothing here has been run by a compiler until `cargo xtask check` says so.

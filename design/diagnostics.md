# Diagnostics

- **Status:** accepted

What an error from the Proverb compiler must look like. The standard to
meet is the Rust compiler's; the aim is to beat it where Proverb knows more
than Rust does, which is at every point where a proof or a permission is
involved.

A poor diagnostic is a bug of the same rank as a wrong verdict.

## What every diagnostic says

1. **What is wrong**, in one line, in the words of the program.
2. **Where**: one primary location in the source.
3. **Why the compiler believes it**: the other locations that made it so,
   each with a label. Where the value was moved. Where the place was lent,
   and until when. Where the permission went. Which path reaches here
   without the fact.
4. **What to do**, when the compiler knows. A change that is mechanical is
   offered as an edit a tool can apply.

## Rules

**In source terms only.** A diagnostic never shows core syntax, a name the
compiler invented, or a logical term the programmer did not write. Every
symbolic value the checker tracks has a provenance, and the diagnostic
prints the provenance: "`n` as it was on entry", "the result of `f(x)` on
line 9", "`v` after the call on line 12".

**Package provenance.** In a consumer's source, prefer its declared
dependency alias. If an inferred type comes from a transitive package for
which that consumer has no alias, describe its origin, for example "the
`Ticket` returned by `a::make()`", and label the defining declaration in
the dependency's source. A note may give that package's canonical identity
and selected release from the resolved metadata; it must not invent an
import alias or suggest that the canonical identity is valid source syntax.
The same declaration can have different local aliases in different files'
package contexts without changing its nominal identity.

Manifest syntax, dependency conflicts, missing sources, and package cycles
are reported by the package-management stage at the relevant manifest
entries. Source import errors belong to name resolution. Both use this
diagnostic standard and the driver's common structured format; concrete
error codes and rendered fixture tests are added with their implementations.

**One cause, one error.** After an error, what depended on it is marked
and produces no further errors. Independent errors are all reported in one
run.

**A stable code for each error.** Codes are permanent and separate from
rule identifiers, since one rule can be broken in several ways that deserve
different messages. Each code has a page in
[diagnostics/](../diagnostics/README.md) with a program that shows the
error, the same program repaired, and the rules the error enforces.
`proverb explain <code>` prints it.

**Plain vocabulary.** The words are the specification's: moved, lent,
whole, open, cannot be discarded, permission, known, cannot prove. No term
from type theory appears in a message.

**Show what was inserted.** Much of what the checker reasons about is
written by the compiler: where a struct is opened and closed, which
permission is passed, where a scope exits. A diagnostic that depends on
something inserted says where it was inserted. `proverb show <location>`
prints the statement with everything the compiler added.

**Two renderings from the start**: text for people, and a structured form
with the same content for editors and other tools.

## What is particular to Proverb

### A proof that cannot be found

The message states the goal, the facts that bear on it, and what is
missing between them. It does not say only that the proof failed.

```
error[P0204]: cannot prove this index is in bounds
  --> src/sum.prvb:14:18
   |
 9 |     while i <= v.len() {
   |           ------------- on this path `i <= v.len()` is all that is known
...
14 |         total += v[i];
   |                  ^^^^ needs `i < v.len()`
   |
   = known: `i <= v.len()`   (loop condition, line 9)
   = missing: `i != v.len()`
help: test for it
   |
14 |         if i < v.len() { total += v[i]; }
```

When a procedure was asked and gave up, the message says which and why:
"`linear` does not reason about `i * 4`".

### A value that cannot be discarded

The message names the value, where it came from and each way out of the
function that leaves it behind.

```
error[P0311]: `buf` still holds memory when this returns early
  --> src/parse.prvb:22:29
   |
20 |     let buf = VecIn::new();
   |         --- `buf` is created here and must be given back with `deinit`
22 |     let header = read_header(r)?;
   |                                ^ returns here on error, with `buf` still held
help: release it on that path
   |
22 |     let header = match read_header(r) { Ok(h) => h, Err(e) => { buf.deinit(alloc); return Err(e) } };
```

### Permissions

A permission is described by what it lets the program do, followed by its
name: "the right to write the memory behind `p` (`PointsTo`)". The message
says where the permission is now: given to a call, stored in a field,
consumed by a scope's exit.

### Models and logical values

A fact about a value's model is printed in model terms, with the model
named once: "`v`, seen as a sequence of numbers". A logical value has no
existence when the program runs. Using one where a runtime value is needed
is its own error, which says so and names the runtime value that could be
kept instead.

### Proof terms

A proof term is never printed unless asked for.

### Errors when the program runs

`abort` reports the source location and what was tested. Logical values,
models and proofs are erased before the program runs, so a runtime message
can mention only runtime values. A formatted message that mentions a
logical value is rejected when compiled, with that explanation.

### Trusted code

When a fact comes from a trusted contract, `proverb explain` and the labels
say that it was assumed and where.

## Errors that are the compiler's fault

The checker of the core should never reject what the elaborator emits. If
it does, or if two checkers disagree, the message says that this is a bug
in the compiler, gives the rule, writes the core program to a file, and
asks for a report. It never suggests the program is at fault.

## How this is kept true

- Every diagnostic has a test that records its rendered text. A diagnostic
  without one is not merged.
- A new rule of the specification comes with the diagnostic for breaking
  it and a litmus program that is rejected for that reason alone.
- A change that makes any recorded message longer, vaguer or less specific
  is reviewed as a regression.
- Review of a diagnostic uses this list:

  1. Could someone who has not read the specification act on it?
  2. Does it show the other location that caused the problem?
  3. Is every name in it one the programmer wrote?
  4. For a proof: are the goal, the relevant facts and the gap all there?
  5. Is there a suggested change, and if it is mechanical, can a tool apply
     it?
  6. Does one mistake produce one error?

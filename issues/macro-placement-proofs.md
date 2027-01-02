# Check the proof assembled by a derive without searching at placement

- **Kind:** task
- **Status:** open
- **Blocks:** completing the proof-sharing decision for RFC 0016
- **Rules:** `macro.template.proof`, `gen.derive.checked`

## Scope

Keep kernel validation of every assembled application. A reusable lemma
can use search at its own definition. Placement may discharge a goal by
an exact local fact, including renaming bound variables. A proof found by
search after substituting the concrete subject does not meet this rule.

The source check in `types/src/check.rs` looks for written evidence on
method exits. A hole inside a separately built list of statements or
match arms is outside that walk. The runtime module generator uses
`strategy::exact_request` for implicit proofs. The corresponding check
must also cover derived methods, logic methods and spliced fragments.

## Verification

- Exercise a valid forwarded fact, a wrong proposition and a provable
  but absent fact, including one hidden in a spliced arm.
- Run the record and enum implementations in `std/clone.prvb` and
  `std/cmp.prvb` under the same restriction. Replace any proof that
  needs search with explicit applications of checked lemmas. Include a
  custom field model whose clone changes a field outside its model.
- Keep `macro-structural-combined.prvb`, the negative proof controls and
  the restarted edit tests. Trace proof requests as well as kernel
  verdicts. A successful kernel check alone cannot show how the proof
  was found.

## Log

### 2027-01-01, PR #1281
Review found that an explicit `# (law)` can itself use an inferred
proof. In particular the record Clone producer uses `prove!` for the
field conjunction, and the Structural producer constructs `Arms`
containing holes. No change to the trusted kernel is proposed.

### Exact-only experiment, 2027-01-01

In a separate build I routed the implicit proof requests of methods
with a generated subject, including logic methods, to the same exact
strategy used by module output. Of ten source-run probes, field-clone,
static-handle-equality and trait-contract still checked. Seven rejected
with P0312. Four (structural-array, structural-combined, structural-options,
literal-struct) need the library Structural proof. The other three were
snapshot-proof, snapshot-arms and snapshot-payload. This is an experiment,
not a change to those programs or their required outcomes.

The snapshot-proof obligation mentions no subject. Check it once at the
definition, then reuse its proof. The Structural record case needs explicit
projections of the conjunction for the field lemmas and reconstruction of
the record equality. Enum arms also need to transport the equality through
the two branch identities. Keep the existing source-run controls while
making those proofs explicit, then turn on the placement restriction.

### 2027-01-02, PR #1281

The module-output path now requires exact evidence for explicit strategies
as well as implicit holes. Logic methods use the exact request for
`prove!(P)`, including inside a generated match arm. A regression test puts
`a === b` in scope and checks that `a === b || a === b` still fails. It
then restores the exact request in the same project.

Structural projects the field conjunction with two checked logic functions.
Clone for records names each clone's output evidence and joins those facts
after constructing the result. The test with a custom model changes the
display field when cloning, while keeping the modeled id. These changes
remove the implicit field arguments and the search for the conjunction.

Still open are the record and variant identity proofs, the distinct-variant
case of PartialEq, and the reuse of subject-independent proofs at their
definition. The exact check on logic `prove!` does not cover a bare `_`
inside a logic body. The twelve source programs run during this change
include snapshot-arms, snapshot-payload, snapshot-proof, structural-combined
and structural-options. They all returned 43 with the driver.

### Proof applications and bounds, 2027-01-02

An application of a local implication could still ask for a premise by
writing `id(_)`. A regression starts with `a === b` and applies an identity
proof to that exact premise, then changes the premise to
`a === b || a === b`. Before this change the second program compiled.
Both the known-domain path and the path that waits for the fill pass now
request the exact fact. Explicit `# (_)` entries, logical slice bounds and
index bounds use the same restriction.

The enum Clone experiment has a separate obstacle. In a match arm,
`at_match` can transport the branch equation to the model using `congr`
as in `macro-model-constructor.prvb`. A payload's guarantee concerns its
model. It gives no equality of the two payload snapshots. To substitute
one payload in the model constructor at a time, an element fragment needs
to carry the logical binder of the substitution with the payload's model
type. A runtime variable substitution cannot do that. Keep the controls
for swapped payloads and for reading proof variables as runtime values.

### Transport through enum constructors, 2027-01-02

Standard-library Clone now uses the pattern equation to obtain the model
of the selected constructor. Each payload clone returns a proof about its
model. The loop calls `replace_payload` with that proof and a function
that rebuilds the model with the earlier copies and the later inputs.
Congruence and transitivity update the equality after each copy. The
empty variant needs only the pattern equation. There is no final request
to find the equality of the whole result.

An element carrying a model local through `Var<Any>` initially looks like
a move. Only a bare local whose declaration, place and argument all have
the exact model projection of the payload may become a logical read at
that slot. The generic three-payload regression checks a clone that
changes the display value while preserving the model. The unmodified
input gives a different answer.

Checking the pattern equation with exact evidence, closing bare holes in
logic methods, and the extensionality step for records remain separate
tasks. Requiring an exact fact for every local `let law = prove!(...)`
also exposes a search in the compiler's `macro-enum-duplicate.prvb`
fixture. Its positive case and the rejected field permutations need to
be exercised with the same explicit transport.

### Ordinary proof arguments, 2027-01-02

Generated runtime methods now supply an exact fact for a positional proof
argument of a logic function. A regression accepts a premise `a` and rejects
`a || a` with P0312. When a return proof needs a matched payload's equation,
bind that premise while the borrow is live. Requests under binders stay in
their original scope. The snapshot constructor test exercises this return
path. Logic methods and local runtime `prove!` still need separate coverage.

### Runtime proof bindings, 2027-01-02

A generated method's local `let law = prove!(P)` now uses the same exact
request as a local proof hole. The enum duplication fixture explicitly
transports the payload laws. Its regression reconstructs the old arm
without the transport and checks for P0312. Reversing two arguments of
the same type is still rejected, this time because the supplied proof
does not establish the resulting equality. This change concerns local
bindings. It does not settle nested requests in logical expressions or
the reuse of subject-independent proofs.

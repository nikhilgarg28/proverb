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

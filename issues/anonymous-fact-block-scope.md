# Anonymous proof facts at a source block exit

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s choice to end facts at the block and export proofs explicitly, recorded below
- **Blocks:** complete lexical proof-context handling in P2 of generic-proof-completion
- **Rules:** `logic.prove`, `logic.capture`, `logic.version`, `logic.eq.replace`, `fn.contract.explicit`, `elab.join`

## Question

Does an unnamed fact about still-valid outer captures remain available after an
ordinary nested source block ends? This concerns a callee's unnamed `gives` and
a standalone `prove` statement. It does not concern retaining a name declared
inside that block, carrying an explicitly returned proof, or extending an
active rewrite directive beyond its specified lexical extent.

Assume `learn(x)` returns an unnamed guarantee `@P(x)`, where `P` is opaque to
the caller, and `lemma(x)` supplies a proof of the same proposition:

```proverb
fn from_call(x: u32) {
    { learn(x); }
    prove(P(x));
}
fn from_proof(x: u32) {
    { prove(P(x)) by lemma(x); }
    prove(P(x));
}
```

Neither example writes `x`. A write still produces a new captured version;
no option lets an old proof silently become a fact about a changed value.

## Existing rules and limits

`logic.prove` says a proof statement adds its proposition "to the facts in
scope". `fn.contract.explicit` says unnamed guarantees "enter the scope
unnamed". Neither explicitly states the block-exit lifetime of such facts.
Active rewrites end at the enclosing block under `logic.rewrite`; named proof
identifiers have ordinary lexical visibility. Decided proof/equation-leaves-
block examples allow explicitly returned proof values to escape.

The existing core checker retains anonymous facts across Block/End, but those
nodes do not encode the source's lexical proof scopes. This implementation
precedent alone does not decide the missing source boundary. Separately,
existing core joins intersect common incoming facts; that established behavior
is not reopened here. A source proof after a continuing join still cannot be
checked separately with each predecessor's private facts.

## Options

A. Retain anonymous facts after the block when they concern still-valid outer
captures. Both examples accept. This avoids extra proof plumbing and follows the
legacy core's fact retention, but nested implementation steps continue enlarging
the later proof context. Name and rewrite scopes remain lexical.

B. End anonymous fact availability at the enclosing block. Both examples reject
unless the proof is explicitly returned/bound outside or re-established there.
For example, a proof-producing block can return `prove(P(x)) by lemma(x)` into
an outer binding and subsequent code can use that binding. This adds boilerplate
and scope bookkeeping, but makes the exported proof context explicit and bounds
ambient proof-search inputs. Recommended given Proverb's explicit signature and
fast-compilation priorities. Neither choice adds generated-code overhead.

## Decision

The owner chose B: **end facts at the block; export proofs explicitly**.
An unnamed fact introduced by a callee guarantee or a standalone `prove` inside
a source block is no longer available after that block ends. Facts that were
already available in the outer scope remain available. Named identifiers and
rewrite directives keep their ordinary lexical limits. An explicitly returned
proof value, or a lawful assignment to an outer kept proof binding, carries the
proof outward. Captures retain their original versions; nothing here permits a
stale proof to describe a modified value.

Both question examples reject. The explicit proof-export alternative accepts.
This governs source fact availability; the kernel may still need earlier
binders to check the final certificate. The implementation must keep that full
mathematical telescope distinct from the facts available to source proof search.
Common-fact intersection at joins operates on the facts available under these
scope rules; it does not prolong an exited scope or an active rewrite.

## Implementation boundary

P2 applies the accepted scope rule in both implementations, including negative
implicit-leak cases and positive explicit-export cases. Closing this decision
records the owner's choice; it does not claim P2 implementation complete. The
build PR records this clarification here without mixing spec/RFC edits into the
compiler changes.

## Log

### 2026-12-04, independent source-control review

Recorded after P1 was committed in PR #66. Independent review found the gap
while separating source-visible proof facts from the kernel's full predecessor
telescope. Presented both alternatives to the owner; no decision assumed.


### 2026-12-04, owner accepts lexical fact scope

The owner answered: "End facts at the block; export proofs explicitly
(recommended)". Recorded option B above and instructed the independent Lean
model and Rust implementation to apply it. The earlier pending-boundary guard
will be replaced by decided acceptance/rejection tests.

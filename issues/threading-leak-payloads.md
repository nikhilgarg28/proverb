# Linear payloads in leak-permitting shared ownership

- **Kind:** decision
- **Status:** open
- **Blocks:** The payload bound and lifetime guarantee of leak-mode Rc and Arc
- **Rules:** `types.class.discard`, `types.class.discard.fields`, `values.drop.discharges`, `types.logical.held`, `mem.alloc.guarantees`, `perm.fields`

## Question

What payload condition permits leak-mode ownership without abandoning
mandatory duties hidden behind Drop? Neither arbitrary T: ?Discard nor a
T: Discard bound alone provides that guarantee.

## Options

1. Require T: Discard plus an additional cleanup/admissibility argument.
   Discard by itself is insufficient: values.drop.discharges allows a wrapper
   to contain linear fields because Drop consumes them. Skipping Drop by
   leaking the wrapper can hide precisely those duties. A node containing
   a linear shared handle may similarly become Discard by implementing Drop;
   that does not make it safe to omit that destructor in a cycle.
2. Admit T: ?Discard with explicit exceptions to mandatory consumption and
   a confinement rule for obligations that must never be leaked. More
   expressive, but changes what clients may conclude from linearity.
3. Introduce a separate leak-admissibility property. Potentially more precise,
   with new transitive/type-erasure obligations and API bounds.

## Required cases

A cyclic graph of ordinary payloads; a hidden Join or unfinished fiber;
a scope share hidden through a dependent/existential field; a handle to
borrowed storage; final release returning a linear T outside leak mode.
No choice is accepted here, and no automatic graph-reclamation theorem is
assumed. An erased ledger cannot enumerate runtime garbage.
Include a Discard wrapper that owns a Join or scope-restoration obligation
and would consume it in Drop. Passing the wrapper into a permanent cycle
must not bypass that obligation. [threading study](../design/threading.md#cycles-and-the-leak-boundary)
distinguishes actual dropping, erased discharge, and permitted leaking.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

### 2026-12-01, storage and owner-lifetime review

Withdrew the earlier claim that Discard excludes linear holdings. The RFC's
fresh review identified the Drop exception; a payload-only bound is not yet
a complete leak-admission rule. The predecessor remains a preserved proposal,
not an accepted change to Discard or mandatory cleanup.

### 2026-12-02, scope and library simplification review

The earlier log's preserved-proposal description no longer applies:
threading.md was introduced in the same PR, not inherited from main. It is
now a study, and the incorrect Discard claim has been corrected in its body
as well as in RFC 0001. Historical log entries are retained.

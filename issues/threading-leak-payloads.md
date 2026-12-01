# Linear payloads in leak-permitting shared ownership

- **Kind:** decision
- **Status:** open
- **Blocks:** The payload bound and lifetime guarantee of leak-mode Rc and Arc
- **Rules:** `types.class.discard`, `mem.alloc.guarantees`, `perm.fields`

## Question

May a leak-permitting owner contain arbitrary T: ?Discard, or must its
payload be Discard?

## Options

1. Require T: Discard. Recommend this conservative starting point: checked
   fields cannot hide arbitrary linear Join, fiber, or restoration duties.
   It restricts graphs containing linear data, and still needs the library's
   own allocation-leak rule and a lifetime argument for admitted handles.
   If every shared handle remains !Discard, a node storing such a handle
   also fails this bound. Supporting cycles then needs a distinct, explicitly
   leak-admitted handle class; a wrapper cannot silently discard linear fields.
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

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.

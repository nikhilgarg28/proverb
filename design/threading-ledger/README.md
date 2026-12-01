# Erased ledger probes

These are open source-level probes for the
[erased-ledger decision](../../issues/threading-erased-ledger.md), accompanying
the [threading proposal](../threading.md). They add no normative expectation
and are not part of the registered `litmus/` corpus. Each file is a separate
package; do not typecheck this directory as one package with repeated names.

The initial files deliberately ask smaller questions than the complete
Access(d) implementation. They own actual PointsTo permissions, not their
snapshots. Pointer snapshots in the entries merely supply dependent indices.
Chapter 9's abbreviated permission notation suppresses logical cell identity.

| File | Question | Intended direction, pending complete validation |
|---|---|---|
| logical-entry.open.prvb | A logical struct owns a permission indexed by an earlier field | Accept |
| recursive-list.open.prvb | Such entries form a structurally recursive linear logical list | Accept if recursive logical ownership is admitted |
| closed-sum.open.prvb | A finite logical sum retains two payload types' actual permissions | Accept; does not prove general existential type packaging |
| extract-restore.open.prvb | A mutable ledger borrow can extract and restore an entry | Accept |
| duplicate-entry.open.prvb | An entry containing a real permission is used twice | Reject for duplication, not for unsupported features |

## Reproduction

From `compiler/`, build the current CLI, then process each file independently:

```sh
cargo build -p proverb-driver
for probe in ../design/threading-ledger/*.prvb; do
    target/debug/proverb parse "$probe"
    target/debug/proverb typecheck "$probe"
    target/debug/proverb check "$probe"
done
```

The final command currently fails for each file. Inspect its diagnostic;
the nonzero status does not establish an intended semantic rejection.

## Observed results

Tested on 2026-12-01 against compiler/model revision
`e52f619a6f7aa5f1d37e1db10ad22f0a3b7adf7b`, with rustc 1.100.1.
The PR changes no compiler/model code.

| Probe | Parse | Name/type-only check | Full check |
|---|---|---|---|
| Logical entry | Pass | Pass | P0300: unsupported snapshot/permission fields and logic fn |
| Recursive list | Pass | Pass | P0300: unsupported snapshot/permission fields and logic fn |
| Closed sum | Pass | Pass | P0300: generic type/payloads and logic fn unsupported |
| Extract/restore | Pass | Pass | P0300: logical/permission fields and logic fn unsupported |
| Duplicate entry | Pass | Pass | P0300: unsupported fields and logic fn; no duplication verdict |

These results show that the surface parser and name/type checker accept the
candidate shapes. They do not show that resource conservation, recursive
ownership, termination, or erasure is implemented or proved. The deliberately
duplicating program passing the type-only stage demonstrates why that stage
alone is insufficient. No runtime behavior or Lean theorem was tested.

## Remaining probes

General existential payload-type packaging still needs a specified spelling
and elimination rule. Do not invent `exists<T>` syntax and interpret its
parser rejection as evidence against the semantic design. After that, test
handle-fragment membership, reserve-fraction split/join, count-cell updates,
allocator identity, indirect self-sealing, and final ledger retirement.

Register decided tests only after their rule is established. Corpus
registration also updates the compiler's whole-corpus snapshots; keep that
work separate from a design-only PR under the repository's current guard.

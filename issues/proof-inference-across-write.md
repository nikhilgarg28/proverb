# Keep the old list when inferring from a proof across a write

- **Kind:** task
- **Status:** open
- **Blocks:** passing a scan's existing cursor and a write guarantee directly to a lemma
- **Rules:** `logic.call.infer`, `logic.call.infer.proposition`, `logic.call.infer.agree`

The [scan](https://github.com/nikhilgarg28/proverb/blob/codex/crucible/examples/bplus/src/impl.prvb)
uses `emit(t, before, slot, _, _, appended)`. Its earlier cursor describes
the old list. The guarantee of `push` relates the old list and the final
list. Both applications should identify the same old list even though
the runtime name now denotes the new contents.

## Reproducer

Use the following as `src/lib.prvb` and run `proverb check --lib`.
The propositions here have trivial bodies to isolate inference from
the scan's ordering proof.

```proverb-loose
use std::logical::{List, snapshots};

type Page = List<Snap<u32>>;

prop At(xs: Page) {
    Here => { true }
}

prop Link(old: Page, new: Page) {
    Moved => { true }
}

logic fn step<a: Page, b: Page>(
    before: @At(a),
    change: @Link(a, b),
) -> @At(b) {
    At::Here @ _
}

fn put(out: &mut [u32])
    needs(@(0 < out.len()))
    gives(@Link(snapshots(snap!(out)), snapshots(snap!(final!(out)))))
{
    let initial = snapshots(snap!(out));
    out[0] = 0;
    let _ok: @Link(initial, snapshots(snap!(out))) = Link::Moved @ _;
}

fn visit(out: &mut [u32])
    needs(@(0 < out.len()))
{
    let mut walk: @At(snapshots(snap!(out))) = At::Here @ _;
    let old = snapshots(snap!(out));
    let before: @At(old) = walk;
    let _ # (changed) = put(&mut out);
    let after: @Link(old, snapshots(snap!(out))) = changed;
    let next = step(before, after);
    walk = next;
}
```

Leave `walk = next` in place. Starting from this file, try each row
separately. Delete each redundant binding. Drop `old` too in the last row.

| Call | On `6537054ed` | On #974 at `047041ffb` |
|---|---|---|
| `step(before, after)` | Checks | Checks |
| `step(before, changed)` | P0200 at `next` | P0200 at `next` |
| `step(walk, after)` | P0200 at `next` | P0300 at `after` |
| `step(walk, changed)` | P0312 at `next` | P0312 at `next` |

## Done when

All four calls must use exactly the same two snapshots. Verify a
nontrivial caller that actually depends on the final list. Reject a
link from another buffer and a cursor taken before an intervening
write. Check both failures and repairs in the same incremental cache.
The diagnostic on failure should identify the conflicting arguments.

Use only the resolved binding, captured versions and selected signature.
Do not search prior statements for candidate proofs or identify two
states merely because the place has the same source name.

## Log

### 2026-12-29, B+ tree in #952

Checked the four reductions on both revisions. On the complete scan,
dropping both annotations gives P0200 on the function on both builds.
Keeping them checks with incremental verification. The reduction changes
the diagnostic location to the call and removes the unrelated search,
tree model and arithmetic.

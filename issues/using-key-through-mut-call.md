# Check a lifetime written through a mutable call argument

- **Kind:** task
- **Status:** open
- **Blocks:** complete detection of escaping references at calls
- **Rules:** `life.scope`, `life.lend`

## Reproduction

```proverb
use std::lifetime::Lend;

fn put<T>(o: &mut Option<T>, t: T) { o = Some(t); }

fn save(t: &u32) {
    let mut o = None;
    using t.lend() as r { put(&mut o, r); };
}
fn main() {}
```

The call can leave a reference in `o` whose lifetime ends before `o` leaves
scope. The same write spelled `o = Some(r)` gives P0234. The second review
of #923 reported this on main at 6537054ed. The example uses neither
`Some` types nor `Any`.

## Verification

Reject the call and the direct assignment with P0234. Check the final
inferred type of the destination at the call, including writes through
fields. Keep the program valid when `o` is declared inside the lending
block, or when the call writes an owned integer to the outer variable.

## Log

### 2026-12-29, review of #923

Reproduced the difference between the direct assignment and the helper
call on the feature branch. The reviewer also reproduced it on main.

# When does an ordinary call begin borrowing its arguments?

- **Kind:** decision
- **Status:** open
- **Blocks:** shared elaboration of overlapping by-value and borrowed arguments
- **Rules:** `values.exclusive.extent`, `values.modes.meaning`, `elab.receiver.order`

## Question

Should ordinary arguments fix their places in written order, with all
borrowed arguments starting access together at call entry? Under that
reading a completed Copy read in `val(&mut n.x, n.x)` is fine. The accesses
in `mix(&mut n.x, &n.x)` conflict, and in `gv(&mut g, g)` the first place
is unavailable by call entry. The special receiver order would remain.

## Log

### 2026-12-30

[Traces and proposed wording](https://github.com/nikhilgarg28/proverb/pull/1091#issuecomment-8248190913).
The extent rule specifies the end of the read. The relative start for
ordinary arguments remains a gap pending review.

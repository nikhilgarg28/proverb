# A fact about every number in a known range is proved with the named strategy `unroll`, and `_` doesn't try the numbers

- **Aliases:** —
- **Date (UTC):** 2027-01-02 05:21Z
- **Rules or area:** `logic.strategy.unroll`, `logic.strategy.unroll.hint`
- **Source:** Nikhil in the Proverb project chat: "Yes unroll is a good name - let's go for it" (04:33Z) and "yep go for it" (05:21Z), the answer to whether they accept RFC 0256 with its spelling after a call.
- **Serves:** —
- **Recorded in:** [RFC 0256](../rfcs/0256-unroll.md), [issue unroll](../../issues/unroll.md). The changed programs `litmus/partial/finish-array.accept.prvb` and `litmus/partial/finish-array.reject.prvb` are approved.
- **Audit:** Keeps `ops.by.ops` of RFC 0036: a call takes the proof with `#`.

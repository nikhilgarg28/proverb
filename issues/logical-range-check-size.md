# Keep proved selections linear in the number of written intervals

- **Kind:** task
- **Status:** open
- **Blocks:** enabling the range notation from RFC 0189
- **Rules:** `logic.fn.model`, `logic.hole`

## Reproduction

Use the [reference file](../compiler/crates/driver/tests/logical_ranges.prvb)
through the end of `width` as a library. Append a generic reader with
one argument `x: List<Nat>` returning `List<Nat>`. Its body starts
as `x`. Wrap the result in `prefix(result, 0)` N times. For a failing
control replace only the last zero with one. For a sharing control bind
each result once, with `let x0 = prefix(x, 0);` and so on. For a total
control nest `take_list(0, result)` instead.

Use a single worker and distinct source files on a fresh cache. Compare
`proverb check --threads 1 --timings-json timing.json file.prvb` with
`proverb elab --core file.prvb`. Limit the size of the output when
testing larger cases. Stop growing the failing experiment as soon as
the trend is evident.

## Log

### 2026-12-29, explicit calls on 6537054ed

The following are single samples of the release compiler under load.
Sizes include the fixed helper declarations. Times in ms are for the
`chapter13-frontend` stage of ordinary checking. This run deliberately
stopped at 16 in the nested case.

| Calls | Nested bytes | Named bytes | Total control bytes | Nested ms | Named ms | Total ms |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 241,152 | 65,309 | 59,685 | 21 | 37 | 16 |
| 12 | 2,998,560 | 68,850 | 60,402 | 150 | 30 | 19 |
| 14 | 11,821,344 | 70,600 | 60,744 | 697 | 130 | 17 |
| 16 | 47,112,480 | 72,350 | 61,086 | 2,356 | 620 | 18 |

The 16-call nested case took 15 ms in `chapter13-check`. The cost
already appears before the final check. Naming intermediate results
limits the size of the printed tree but still leaves substantial work.
A separate run rejected the invalid final count at depths 2, 4 and 8
with P0312. This is an issue in the existing call form, independent of
the proposed syntax.

A new lowering must avoid embedding the earlier range in both the
receiver and every instantiated proof. Check the generated terms as
well as the time to construct and traverse them. Keep the original
invalid final count as a negative control. Do not enable brackets by
expanding to the nested calls in this experiment.

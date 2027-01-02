# Notes for the blanket impl work

Collected while reviewing PRs 1280 and 1281, on 2027-01-01.

## scan/
`blanket.py` reads Rust source text and writes `blanket.json`, one entry per
blanket impl. `tally.py` sums it up. Input was Rust 1.101's std and the 203
crates in `~/.cargo/registry/src`. The sparse clone of rust-lang/rust that it
read was temporary, so to run it again, clone that and fix the path.
It reads text, not types, so the shares are good to a few points.

| What the impl needs | Count | Share |
|---|---|---|
| It is the trait's only impl | 121 | 59% |
| Headers can't overlap | 6 | 3% |
| A closure or function pointer differs from other types | 24 | 12% |
| Some type does not implement a trait | 54 | 26% |

`typenum`, `zerocopy` and std's internal specializations are left out.
Of the 127 impls in the first two rows, 109 end by the simple rule "a bound on
the same type is fine if its trait never leads back to this one".

## programs/
Small programs that use `universal impl<T>`, run on PR 1281 at 0532a75303.
Drop the word `universal` to reuse them. Results there:

- u01, u15, v01: P0907 when the trait is used as a bound. u13: the same as a
  supertrait. Main has this too, with `derive impl`.
- u14: a default method with an empty impl gives P0203 "no method".
- v03: the associated type isn't resolved even for a concrete type (P0200).
- u08: a trait with its own type parameter is refused.
- u03: plain `<T>` leaves out types without `Discard` (P0225). u04, with
  `T: ?Discard + ?Send`, works.
- u05, u06: a second impl gives P0235. v04: an impl in another module gives
  P0238. Both are good errors under the old rule.
- u10: an inherent method wins over the trait's method. This works.
- u02, u09, v02, and the first form of u12 were wrong programs of mine.
  Don't read a compiler fault into them.

## macro-review/
The programs and timing scripts behind the review of PR 1281. Run them with
`PROVERB` set to a release build of the driver.

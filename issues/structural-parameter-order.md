# How many parameters may witness structural descent?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil accepted RFC 0257 on 2 January 2027 at 05:16 UTC.
- **Blocks:** nothing
- **Rules:** `logic.fn.total`, `logic.fn.total.nested`

## Question

Must every recursive call shorten the same parameter, or may a call
keep the first argument and shorten the second while another shortens
the first and grows the second?

## Options

1. Require one parameter to shrink at every call. This excludes `lexgrow`.
2. Allow the two-parameter example only.
3. Allow any finite number of parameters, with a single order for all
   calls. The first changed argument must shrink. This accepts both
   match orders of `lexgrow` and refuses `loop1`.

## Log

### 2027-01-02, PR #1367

Nikhil [allowed the two-parameter case](https://github.com/nikhilgarg28/proverb/pull/1354#issuecomment-8299047199)
at 04:33 UTC and [accepted option 3](https://github.com/nikhilgarg28/proverb/pull/1367#issuecomment-8299632739)
at 05:16 UTC. The [comparison issue](recursive-logic-comparison.md)
tracks implementation differences.

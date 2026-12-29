# A method bound on an implementation parameter reaches Core with the wrong signature

- **Kind:** task
- **Status:** open
- **Blocks:** using a required method with its own bound on the enclosing implementation parameter
- **Rules:** `core.check.trait`, `gen.trait.contract`, `elab.evidence`

## Reproduction

Save this as `method_where.prvb` and run `proverb check method_where.prvb`.

```proverb
trait Mark {}
trait Base<Q> { fn code(&self, q: &Q) -> u32 where Q: Mark; }
struct Key<Q> { value: Q }
impl<Q> Base<Q> for Key<Q> {
    fn code(&self, q: &Q) -> u32 where Q: Mark { 7 }
}
```

The compiler reports P0907 on the method. Core says that `code` does
not take the parameters of its implementation first. Removing both
`where Q: Mark` clauses makes the file check.

## Required behavior

Keep the method's evidence separate from the enclosing implementation's
parameters. Check the program through Core. Add a call for a marked query
and reject a call with an unmarked query at the caller. Keep the existing
method signature and evidence checks. This uses ordinary traits and is
independent of RFC 0173.

## Log

### 2026-12-27, PR #920

Raised in the [follow-up review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109993878).
Reproduced both outcomes with a driver built at `1a01af3`.

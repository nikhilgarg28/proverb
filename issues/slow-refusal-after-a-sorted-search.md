# Refuse a wrong claim after a sorted search in well under a second

- **Kind:** task
- **Status:** open
- **Rules:** `logic.hole`

## Goal

`proverb check` refuses this program with P0312, which is right, after about
23 seconds:

```
fn first_match(s: &[u32], key: &u32) needs(@(0 < s.len()), @(s[0] === key)) {
    if !s.check_sorted() {
        return;
    }
    match s.binary_search(&key) {
        Ok(i) => {
            let _first: @(i === 0) = _;
        },
        Err(_) => {},
    }
}
```

Without `s[0] === key` the same claim is refused in 0.5 s. The two other
facts in scope are quantified: `check_sorted` gives that the elements are in
order, and `binary_search` that the elements up to `i` are at most `key` and
those after it are not. Claiming that nothing before `i` equals `key`, with a
`forall`, takes 26 s. Samples of the running compiler are in the search's
forward steps and in the kernel's comparison of types below them.

A refusal is what a programmer sees while writing a proof, so it must not take
longer than a proof that is found.

## Verification

The program above is refused in under a second in a dev build of the compiler.
The time of accepted programs and of checking std does not grow.

## Log

### 2026-12-25, turning std's `.prvb.in` files into ordinary tests

Found by a test that `binary_search` does not promise the first match. The
test in `compiler/crates/testkit/tests/std-refusals/slices.prvb` states its
claim about the first element only, which takes about 5 s.

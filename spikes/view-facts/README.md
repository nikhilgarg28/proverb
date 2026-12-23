# Spike: facts that follow a view, in elaboration

Not to merge. An alternative to the Core place form of RFC 0106 (PR 475).

A call proves something about a slice it was lent. When the owner is read
again, through another `a[..]` or another call of a view function, the fact is
about an equal content and not the same one, so it is not met. Here
elaboration restates such facts for the owner and for the next view. Core's
rules and proof search are unchanged; the kernel checks each proof.

- **Arrays** (`carry`, `carried`): along `List.range_splice`, a new lemma
  proved in `ListLemmas.lean`. The callee must state that it keeps the length.
- **View functions** (`carry_view`, `moved`): along the equation in the
  function's contract, at the start and the end of the view.

## Results

The `.accept` programs check and the `.reject` ones are refused.
`owner-*` use a stand-in for `Vec`, since `std` has no slice view of `Vec`:
the bodies of its two view functions loop, and only their contracts matter.
A struct that holds an array was not tried: this branch has no snapshot type
for one as a logic parameter.

std, one target, clean cache, the final code against the stack, four runs
each in turn: 23.4 s wall and 38.4 s CPU against 23.8 s and 40.6 s, no
measurable difference. An earlier round of two runs each had shown 27.3 s
against 23.9 s; it did not repeat and the cause was not found.

`sort(&mut a[..])` repeated on one array, then nothing else:

| Calls | Stack, Core bytes | Both, Core bytes | Stack | Both |
|---|---|---|---|---|
| 1 | 48,572 | 1,065,647 | 0.29 s | 0.28 s |
| 2 | 156,072 | 5,764,802 | 0.31 s | 0.59 s |
| 3 | 479,018 | 19,556,962 | 0.39 s | 1.64 s |
| 4 | 1,448,291 | 60,545,444 | 0.55 s | 5.03 s |
| 5 | 4,356,542 | 183,027,682 | 1.02 s | 15.10 s |

The stack grows threefold a call by itself: the content of `a` after a call
holds the old content more than once. Restating multiplies that.
Two forms do not grow so: one named view, `let v = &mut a[..]` (48 to 50 kB
for 1 to 6 calls), and the stand-in for `Vec` (0.20 to 0.97 MB, linear).

## Tests

On this branch `litmus_marks` (5) and `proverb-elab` pass. `array_slice` had
40 of 41 passing; the last, `reading_an_array_after_moving_a_record_out_of_a_slice`,
restated a fact that holds a proof about the old value, which the kernel
refused. Such facts now stay behind, and that test passes. The full suites
were not run again after that fix; the examples and times here were.

## What it suggests

For arrays, elaboration could keep one hidden view of `a` across uses of
`a[..]`, as if it were named, and end it at the next other use of `a`. That
needs no lemma and no restated facts. It is not built here.

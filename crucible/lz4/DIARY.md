# 01 · LZ4 diary

I revisited the decoder at `7121e1c56`. I wanted to know whether a
successful check would notice if it produced the wrong page.

## The experiment that changed the contract

I changed the match loop to write zero instead of the history byte.
It checked. Both `extended_match` and `overlapping_match_and_exact_fit`
aborted. Removing the zero-distance guard, on the other hand, got P0312
at the call to `expand`. The original proof knew enough to keep the copy
inside the buffer, even when the copy itself was useless.

I strengthened [`expand`](src/lib.prvb) with two facts about the **final**
buffer. Everything before `start` is unchanged. For every destination in
the match, its byte equals the one `distance` positions earlier. These
facts work together. Without the first, filling both the history and the
match with zero would satisfy the second. Looking at the final buffer
also handles overlap. For distance two, the third new byte must equal
the first new byte.

The zero-producing loop now gets P0312. So does reading from `at - 1`
regardless of distance. The proof survived replacing `at - distance`
with `start - distance + i` and rewriting the guard as
`!(distance > 0 && distance <= written)`.

## What it cost to write

The interesting part of the executable loop is still one read and one
write. The hard part was carrying a fact about **two** older positions
through the next write. Search failed even with the two `modified_at`
facts in scope. I had to save the previous invariant, use `kept` once
per position, turn snapshot equality into byte equality with `congr`,
then chain those equalities with `trans`. The result is precise and
local, but expensive to read. A reusable lemma for preservation of a
relation between two earlier elements would help here.

Coming from Rust, I tried `*pos += 1`. P0206 explained exactly why
`pos += 1` is right. A parameter taken by `&mut` is already the place.
Deleting the loop's length invariant also cost me a bounds proof on the
first read, despite the slice having no resizing operation.

## What still needs tests

The public `decode` contract still promises length and bounds. It says
nothing about which blocks succeed or whether each literal came from
the right position. Zeroing the **literal** copy still checks and fails
three tests. Requiring only five tail bytes for a short match gets past
the checker too. The named `terminal_restrictions` test caught it.
The failure output was just an explicit abort, so keeping malformed
cases small helped. All seven client tests and all 21 liblz4-generated
byte comparisons passed on the final code.

## Timings

In the [shared run](../README.md#measurements), ten fresh checks had a
median of 248.66 ms. A development build took 300.00 ms, its unchanged
rebuild 282.43 ms and a release build 334.67 ms. All five typed bodies
were reused every time. The rebuild still spent 95.67 ms in
`chapter13-check`. Decoding and summing a 4 KiB page took 1.32 µs
per call over batches of 32,768. The earlier README figures came from
another machine. The paired comparison is more informative about the
cost of the new proof.

# 02 · JSON diary

## Making success part of the spec

I wanted a client that could call `project` without handling a failed
selection. The [public rule](src/spec.prvb#L12) now covers singleton
objects like `{"count":123}` queried with `count`. The key may have any
number of lowercase ASCII letters, including zero. The value has one
or more decimal digits, with a leading zero only for zero itself.
There are no escapes or spaces. The digits need no fixed machine width.

Five punctuation bytes and the name account for everything outside
the value. A caller with space for the digits gets a successful
projection. In the `None` arm of the result contract I wrote

```proverb
input.len() <= out.len() + key.len() + 5
    ==> !Counter(snapshots(snap!(input)), snapshots(snap!(key)))
```

The [external caller](tests/documents.prvb#L292) returns a plain
`usize` and a `LastValue` guarantee. The impossible branch is just
`None => std::ops::unreachable(_)`. It still uses the same public
`selected` theorem for the answer.

That caller alone would check even if no input satisfied `Counter`.
The [next client](tests/documents.prvb#L319) constructs an object
from an arbitrary lowercase letter and an arbitrary digit. It proves
the request qualifies using the bytes alone, then calls the first
client with a one-byte buffer. Its proof needed the equalities
`i === 0` for the name and `i === 5` for the digit. At runtime the two
endpoint cases also check the precise length and output byte.
Changing the digit bound from 57 to 58 would admit a colon. P0312
then pointed to the failed range claim at the digit in the independent
client.

### Cost of a small positive grammar

The human spec describes the punctuation, the matching name and the
digits. It imports no parser success claim into `Counter`. I chose a
[specialized reader](src/counter.prvb#L206) for that family because
the existing parser's intermediate contracts permit rejection at
every step. A successful fast path builds a [full document proof](src/counter.prvb#L134)
in the existing grammar and reuses `write_field`. A miss rules out
`Counter` and falls back to the general parser. This adds executable
code and can scan a prefix twice. It gives no completeness guarantee
for `locate` or `valid` on their own.

The proof of a mismatch was a good use of a custom proposition.
One wrong byte at a known index contradicts a universal clause.
The clumsy part was getting the premise past the function boundary.
With anonymous bounds in the quantified reads, applying the name
clause to the mismatching index gave P0312. Quantifying the two
bounds explicitly and passing them to `read_at` worked. Reading the
five punctuation bytes before testing them also avoided a large
nested short-circuit condition in the failure diagnostic.

The [mutation runner](../check_scenarios.py) replaces the whole body
of `project` with `None`. P0312 points at that return. I then tried
rejecting nonempty keys only after the specialized reader missed.
That still verified. The runtime test `last_equal_key_wins` failed.
The success guarantee covers a real family and leaves duplicate keys,
whitespace and most other valid requests outside it.

### Timings with the counter reader

The ten client tests passed in both profiles. The
[reference generator](compare.py) checked 24 projections against
Python, including an empty name, a 33-letter name and a 41-digit
integer. At JSONTestSuite revision `1ef36fa01`, `valid` passed 95
required acceptances and 188 required rejections. Those 283 tests
exercise the general parser. Only the projection tests use the new path.

I compared the package at `615f85708` with the extra contracts and
reader, on the same release compiler. Four alternating pairs of fresh
single-worker `check --lib --deny-warnings` runs used a median 7.72 s
and 9.60 s of child CPU time. Unchanged runs went from 9.02 s to
11.16 s despite reusing 37/37 and 44/44 typed bodies respectively.
The first pair also passed `--verify-incremental`. Other builds were
running. Even the fresh baseline varied from 5.69 to 9.57 s. These
figures measure the extra example code and proofs under load.

For runtime I used the release object with the
[standard harness](../../perf/runtime/harness.c) timed with
`CLOCK_PROCESS_CPUTIME_ID`. The following are medians of 15 alternating
pairs after warmup, 524,288 calls per batch, seeds 42 down to 39.

| Workload | Original ns per call | With counter path |
|---|---:|---:|
| Existing 73-byte nested document | 1,078 | 1,043 |
| Singleton field with a variable number of digits | 208 | 82 |

For the second row I used the key `count`, took `seed % 9` leading
bytes of `12345678`, appended the ASCII digit for `seed % 10` and
closed the object. I passed just that prefix of the input array,
a nine-byte output and the original checksum loop. The harness checked
each expected answer independently. At fixed width LLVM had eliminated
the entire parse in the new version. I inspected the emitted code
and discarded that timing. The variable-width result is specific to
this client. On the ordinary workload the two sample ranges overlap.

## One public theorem, two ways to reach it

This was the earlier contract, before the counter guarantee.

The [spec](src/spec.prvb) lifts a fact I originally had to derive in
the test package into the library. The [outside caller](tests/documents.prvb#L173-L196)
can now pass the success proof from `project` to `selected` and get a
`LastValue` proof. It no longer needs to unpack a parse tree.

I wanted the private scenario to try a different route. It locates a
field, checks for a nonempty span and emits it into a document-sized
buffer. At that point the caller has a document proof and a compaction
proof. Bare `prove!` couldn't turn those into the last-match claim.
The [filled block](src/impl.prvb#L69) constructs `Projection::Field` with
the actual span and applies the same public theorem. This is where the
public model pays for itself. A caller can assemble the evidence even
when it came from two different operations.

I changed the claim and its proof to use the entire input as the query.
P0312 at the projection constructor caught the mismatch. A much worse
edit passed verification. I made `project` return `None` unconditionally.
Four of eight runtime tests caught it. The public theorem needs a
successful result and the private scenario exercises the other path.
Neither forces `project` to succeed. A client with a checked nonempty
span and enough space *can* demand success from `emit`.

All eight tests passed in development and release. In three samples
of the [existing benchmark](README.md#work-per-call), the median fresh
check took 1,975.74 ms and the release workload took 518 ns per call.
These figures cover the package with the new API. The runtime driver
still exercises the original workload.

## Can a caller rely on the last matching field?

I wanted the proof to distinguish these three answers for the query `a`
on `{"a":1,"a":2,"b":{"a":3}}`. The first match is 1, the last top-level
match is 2, and the last occurrence anywhere is 3. Only **2** is right.

The [client](tests/documents.prvb#L173-L196) now derives two facts from a
successful `project`. The selected name matches the requested sequence of
Unicode scalars, and **every later top-level field has a different name**.
The output is the compaction of precisely the selected value's source span.
The checked client works on arbitrary byte slices. A separate test runs the
example above and checks the byte and the offsets.

### Two ways of saying “last”

The parser walks forwards and stores one candidate. I proved
[Selection](src/document.prvb#L84-L101) at each update. A matching
top-level field replaces the old candidate. Every other entry keeps it.
But reading the loop invariant as a client meant mentally replaying the
whole parser. I wanted a way to ask what comes *after* the chosen field.

[Last](src/document.prvb#L425-L540) starts at a matching name, its colon
and a complete value. It can extend past a comma and a field only with
evidence that the next name doesn't match. It ends at the closing delimiter.
The separate `last_match` lemma works backwards through a completed parse.
A replacement gives the starting witness. A keep step uses the induction
hypothesis and proves that this name differs. An empty object, array with
no match or primitive can't supply a nonempty selection. The only bytes the
caller permits after the root are whitespace.

My favorite experiment was weakening the *model*. I let a keep step ignore
a matching name, without touching the parser. The proof failed at
`prove!(found === false)`. That told me exactly which part of the policy
the client relied on.

### What ties that theorem to the input?

An abstract sequence of hits would be easy to invent. I wanted evidence
for the field names, the boundaries of values and the bytes written.

- [Strings](src/strings.prvb) tracks a cursor in the name and another in
  the key. Scalar steps consume UTF-8 bytes or a JSON escape, including
  four hex digits per code unit and the surrogate-pair calculation. A failed
  key read needs a reason such as exhaustion or an invalid continuation.
  After a mismatch the parser still validates the rest of the name. At the
  closing quote the key must also be exhausted for a match.
- [Tokens](src/tokens.prvb) accounts for the exact keywords, the four
  whitespace bytes and the separate parts of numbers. I could leave number
  conversion entirely out of the proof. Spelling is what the writer preserves.
- [Parsed](src/document.prvb#L105) links each child to its parent using byte
  offsets and depth. A container records whether an entry or separator is
  due. This rules out a trailing comma. Closing the root and consuming the
  trailing whitespace yields `Document`. Both `valid` returning true and
  `compact` succeeding now carry evidence of acceptance by this grammar.
- [Projection](src/lib.prvb#L350-L404) feeds the selected slice to the
  existing `Compact` relation. The slice model reduced directly to
  `drop_list(lo, take_list(hi, xs))`. That was a pleasant surprise after
  the work needed to transport cursor equalities elsewhere.

### Ruling out failure after selection

I split the public operation into [locate](src/lib.prvb#L94-L131) and
[write_field](src/lib.prvb#L359-L405). The existing `project` uses both.
The second call requires evidence relating this span to this input and
query. In [emit](src/impl.prvb#L47-L67), a buffer at least as
large as the uncompressed span rules out `None`. The key model and proof
arguments disappear at runtime. A shorter buffer can suffice when there
is whitespace to remove.

The remaining gap is at the front door. I haven't proved that the parser
accepts every document admitted by the model or that a failed `project`
means there was no matching field. The evidence is about successful parses,
and the grammar itself is hand-written. This is why I still ran all 283
required JSONTestSuite cases and 16 independent Python projections. They
passed, as did all eight package tests in both profiles.

| Edit in a scratch copy | Result |
|---|---|
| Ignore the name, take only the first hit, or let a nested hit replace the candidate | P0312 at the selection proof. |
| Accept a key prefix or add one to every decoded surrogate pair | P0312 in the string reader. |
| Ignore trailing garbage or write the wrong span | P0312 at end-of-input or span-width evidence. |
| Overwrite byte zero after producing the result | P0312 at the public return. |
| Refuse to write a located field even when there's space | P0312 at the new early return. |
| Reject every nonempty query in `project` | Checked. Four client tests failed. |
| Swap `depth == 0 && found` to `found && depth == 0` | Checked and all eight tests passed. |

### What was hard to express?

The [logic helper, now exported as `selected`](src/impl.prvb#L34-L45) is short. I
first tried unpacking the existential witnesses in the runtime function.
That got P0232 because a match on a proof must produce a proof. Separating
the small reasoning step made it clear that the output size comes only
from the executable call. [P0232](https://github.com/nikhilgarg28/proverb/blob/ddefaad7a055f0b43838841eb8bf06c4a01e7ee8/diagnostics/P0232.md)
now suggests computing the value separately and unpacking the witness
in a proof-returning `logic fn`. The two examples on that page show
the failing and working forms.

The big cost was stating the grammar, carrying byte positions through
each call and converting equalities at cursor joins. For example, even
when a failed delimiter check leaves the cursor in place, I needed to
transfer `Byte` evidence between the two names with `subst`. I also needed
`congr` to carry a wrapping multiplication result into the bitwise OR in
UTF-8 decoding. A library of cursor and slice lemmas would be a useful
first experiment before adding more automation.

I had an especially slow edit cycle when the dispatch, opening delimiter
and member loop lived in one function. One library check took 9.7 seconds.
Extracting `entries` with a checked prefix as its starting condition brought
the next check down to about 1.1 seconds. Those are individual observations.
A per-function breakdown of proof search would help distinguish an expensive
obligation from an oversized context.

### Cost of the projection proof

From `4f1d21699` to `a5e1ade90` the formatted library grew from 609 to
1,867 lines including comments. That includes refactoring the parser.
Ten fresh single-threaded check pairs, alternating which revision ran
first, gave medians of **320.47 and 1,967.03 ms**. All ten pairs were
slower. The median within-pair increase was 1,638.51 ms. Almost all the
change in stage medians was in `chapter13-check` (140 to 1,676 ms).

For ten alternating pairs of 65,536 calls on the same workload I measured
256 and 283 ns per call. The median within-pair difference was 13 ns.
I changed executable code too, including the parser helpers and how
keywords are read. The linked harness's `.text` grew from 4,700 to 4,876
bytes. These numbers compare two implementations and don't isolate the
cost of erasure.

The separate ten-sample `bench.py` run at `a5e1ade90` gave 2,237 ms to
check, 1,976 ms to build in development, 1,985 ms to rebuild, 2,311 ms
for release and 277 ns per call. All 40 compiler samples and ten batches
succeeded. Even with all 36 typed bodies reused, an unchanged rebuild
spent a median 1,633 ms in the core checker. That's the part of the edit
cycle I'd work on first.

## First pass at `86134d5af`

The following notes cover the earlier version with a verified compactor
and a projection contract limited to bounds.

### From cursor bounds to an output model

The first useful proof was cheap. I could pass a mutable cursor down
through the parser, promise that it never goes backwards or past the end,
then return a bounded span. That let the caller slice the selected value
without another range check. A count within bounds would still allow a
writer to output nothing but zeroes.

I wanted a caller of [`compact`](src/lib.prvb) to get an actual statement
about the result. I wrote `Emitted`, a recursive proposition with three
ways to build a proof. Start at two empty prefixes. Skip one of the four
JSON whitespace bytes outside a string. Or copy the exact input byte to
the next output position and update the quote and escape state. A copy
is required inside a string, even for a space. `Compact` requires a
derivation covering the entire input. The [client](tests/documents.prvb)
obtains it on success with `let _trace: @json::Compact(...) = _`.

This was the most pleasant proof of the three programs. The loop could
extend a proof one constructor at a time, mirroring the two branches
already there. I didn't have to prove a list concatenation theorem.
Naming the nine parts of the copy step was worth it. With nine holes,
P0312 pointed at the entire constructor. With names, it pointed at the
specific missing fact. I also needed an explicit `subst` to turn the
final cursor into the input length.

### Where that proof stopped

In scratch copies, writing zero, stripping spaces inside strings, and
toggling quote state on byte 35 each got P0312. Swapping the operands
of `quoted || !blank` checked. Ignoring the field name and always picking
the last top-level value also checked. The missing-key assertion in
`last_equal_key_wins` failed.

That proof specified how existing bytes were compacted. It didn't define
JSON grammar, establish that `valid` recognized it, or relate the selected
span to the requested key. At this point `project` called the verified
writer and its public contract exposed only the length facts. I wanted a
decoded object model before promising last-key-wins behavior to a client.

### Writing and testing

Rust habits made the fixtures harder than the parser. A byte character
works. A byte string in the same position failed during checking. I used
arrays of byte characters and generated the larger cases with Python.
`?` on cursor helpers worked well. Ignoring a returned value required
`let _ =` (P0289). I split short-circuit calls that both mutated the
cursor and carried an explicit bounds fact across each branch. The short
version lost the proof at the next call.

All six client tests passed in both profiles. The optional comparison
passed 95 required acceptances, 188 rejections and 16 Python projections.
The named cases made a failed input easy to locate. The corpus also let
me exercise two enormous malformed inputs without writing giant literals.

### A bound on both short-circuit paths

The [extra parser test](cursor.patch) asks for another byte immediately
after two calls to `eat` joined by `&&` or `||`. Apply the patch at the
repository root, then run `proverb test --lib --verify-incremental` in
`examples/json`. At `ec9eb3097` the first `let last` failed with P0312.
The next call needed `pos <= input.len()`.

After `a && b`, either `a` failed and its cursor is still current, or
`b` ran and its postcondition describes the cursor. Both paths already
supply the same bound. The [join fix](https://github.com/nikhilgarg28/proverb/commit/8ebd2b639)
checks the proof on each path using the cursor that actually reached
the next call. It saved me a separate proof variable.

I ran the test with this change. It passed for a skipped call, two
successful reads and a retry after a failed read. I then inserted
`prove!(pos === 0);` before `let last`. That failed with P0312 and
removing the claim restored the pass. The driver tests also reject a
strict bound and a write without a bound on one path. An explicit
block still ends its local facts. To carry one out of that block I
need to update a proof binding inside it.

I repeated a reduced pair of short-circuit calls 16, 32, 64 and
128 times at `ead7a99fe`. Separate functions took median process CPU
times of 375, 496, 408 and 676 ms. One chain took 401, 494, 403 and
981 ms. Requiring the false strict bound on the last cursor failed at
all four sizes (515, 352, 421 and 507 ms separately, 315, 322, 378 and
609 ms in one chain). Each median is over three one-worker release
checks in alternating size order under concurrent load. These include
startup. They test both paths at increasing sizes and are too noisy
to infer an asymptotic bound.

### Reduced cases

Each of these independent library files got P0300 under `proverb check`.
The first reports a string literal the compiler cannot read.

```proverb
fn first(b: &[u8]) -> bool { b.len() > 0 && b[0] == b'a' }
pub fn example() -> bool { first(b"abc") }
```

The second reports an unsupported model expression. Binding the slice
first, then taking its snapshot, worked in the client.

```proverb
pub fn example() {
    let a = [1u8];
    let _s = std::logical::snapshots<u8>(snap!(a[..]));
}
```

With [#967](https://github.com/nikhilgarg28/proverb/pull/967) the
second example checks. I proved the direct snapshot equal to the one
through a named loan. After a write, reusing the old snapshot failed
with P0312. Reading through a conflicting exclusive loan failed with
P0307. This covers the full `[..]` range. The [byte string fix](https://github.com/nikhilgarg28/proverb/pull/973/commits/5562a8d73808db742fe2ec4e199be9c642456655)
in #973 also lets me pass `b"abc"` directly to a shared byte slice.
The driver tests use empty strings, embedded zeroes and bytes above
127 on C and Cranelift in both profiles. An LLVM release test picked
up a one-byte edit. A mutable borrow still fails with P0220.

In a deliberately failing client, the strategy diagnostic with
[#964](https://github.com/nikhilgarg28/proverb/pull/964) now names
`LastValue(input, key, out, n)`. That makes it possible to tell which
buffer the evidence concerns.

## Moving both ends of a span

In [this variant](congr2.patch) of `move_span`, the two equalities
are about the endpoints of a selected field. I used
[`congr2` in #973](https://github.com/nikhilgarg28/proverb/pull/973)
at `ead7a99fe` to apply both to the same proposition
`Last(xs, key, end, close, ready, i, j)`. That gives equality of
propositions. `subst(same, |p: Prop| p, h)` carries the existing proof
across it. This still takes two lines. The benefit is writing the
long predicate once, without an intermediate half-updated span.

Swapping `i` and `j` failed with P0312. Repairing the same checkout
passed incremental verification. I initially ran the library target
and got zero tests. Running `proverb test --json --verify-incremental -j 1`
included the integration target and all eight document tests passed.

## Where to prove a hex digit

I ran `proverb check --lib --threads 1 --proof-timings --timings-json times.json`
on the [#973 driver](https://github.com/nikhilgarg28/proverb/pull/973)
at `ead7a99fe`. The most expensive request in the whole parser was
[one constructor](src/strings.prvb#L262) inside `quad`. The four
underscores together took 1,802 ms in that fresh check and 2,682 ms
on repeat. There was one measurement for the group.

The [patch](quad.patch) names the byte read, cursor advance and digit
value just after `digit(c)?`, before updating the accumulated number.
It names the count after incrementing it. All four facts are unchanged.
They now check in a smaller context close to the calls that supply
them. The **entire function** took 153 and 204 ms in the corresponding
profiles. These are illustrative runs under concurrent load.

To separate the effects I tried naming one fact at a time, naming all
four late and leaving one anonymous at a time. No single name fixed
it. Naming all four at the end still cost about a second in `quad`.
Leaving only the count anonymous was cheap (213 ms). Leaving any one
of the three earlier claims anonymous cost 856–1,202 ms. This points
to the context at the point of search. It doesn't identify which
search step accounts for the cost.

I applied the patch in a clean copy and alternated the two packages
for six pairs on one CPU. Each started fresh and ran a second check
in place with `--threads 1 --deny-warnings --timings-json times.json`
and detailed proof timing **off**. All fresh checks reused zero typed
bodies and every repeat reused them all. Median paired process CPU
time fell by **979 ms fresh** (548–1,229 ms) and **674 ms unchanged**
(195–1,316 ms). The two `build --bin json --emit c` files matched
byte for byte (160,952 bytes). Incremental verification and the eight
document tests passed. I kept the original client in the benchmark so
that a compiler change can be measured against the same expensive case.

## Timings

The [shared run](../PROGRAMS.md#measurements) gave medians of 324.16 ms
to check, 442.31 ms to build in development, 367.10 ms to rebuild, and
554.17 ms to build in release. All 20 typed bodies were reused on every
rebuild, yet `chapter13-check` alone took 136.81 ms. Rebuilds ranged
from 311 to 719 ms. I would not rely on a fixed speedup. Parsing,
projecting, compacting and checksumming the 73-byte fixture took 276 ns
per call in batches of 65,536. That's a small, cache-friendly document.

## Repeating the experiment

Run `python3 examples/check_scenarios.py --mutations --package json`
from the repository root. On `6537054ed` the original passed and each
omitted proof failed at its goal. The [mutated program](../check_scenarios.py)
verified and `last_equal_key_wins` failed.
The earlier version could reject every nonempty query. The current
runner also checks that returning `None` unconditionally fails at the
return and that the remaining mutation still passes verification.

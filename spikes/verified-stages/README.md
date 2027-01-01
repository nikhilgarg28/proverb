# Spike: a compiler stage in Proverb, exported to Lean and to Rust

To continue this work, read [HANDOFF.md](HANDOFF.md) first: it says what still
runs on today's main, what comes next, and what is decided.

The plan this tests: write the compiler's stages in Proverb, one at a time,
each with a proof that its output is valid. Until every stage is ported, the
pipeline stays in Rust and calls the ported stages as generated Rust. Lean
checks the same functions and theorems, so that Proverb is not the only judge
of its own compiler.

## Questions

- **A.** How feasible is it to write a stage in Proverb with a complete proof?
- **B.** How feasible is it to export Proverb to Lean, both the specification
  and the code it is about, and have Lean check the theorem?
- **C.** How feasible is it to generate reasonable Rust from plain Proverb and
  its `std`, with no imported libraries?

All three use one example, [stage/scopes.prvb](stage/scopes.prvb): given a
program as a flat list of tokens (open a block, close a block, declare a name,
use a name), find the declaration a use refers to. It has nested blocks and
shadowing, and nothing else of a real resolver.

## Answers

| | Answer | What stands in the way |
|---|---|---|
| A | Works for this function. A whole stage cannot be written yet. | `std` has no `Vec`, nothing can be proved about a slice a function writes, and checking the one function with a loop takes 21 s |
| B | Works, for the part of the language covered. | Coverage: structs, enums, `&mut`, generics and recursion are not exported yet |
| C | Works now, for almost everything the compiler accepts. | Rust's borrow checker refuses some valid Proverb, and `Ref`, `using` and raw pointers have no translation yet |

### A. A stage with a complete proof

`resolve` returns the nearest visible declaration or `None`, and its `gives`
says exactly that. Nothing is assumed. The specification a person has to read
is `below`, `visible`, `none_from` and `valid`, with the list functions under
them.

| Lines | |
|---|---|
| 31 | code that runs |
| 17 | contracts |
| 38 | definitions of the specification and of the loop's invariant |
| 291 | proof: 262 of lemmas, 29 inside the code |

- Seven broken versions ([stage/broken.py](stage/broken.py)) are all rejected.
- The compiled function agrees with a direct reading of the specification on
  every program of up to 7 tokens: 1,513,672 lookups
  ([stage/brute.c](stage/brute.c)).

**Checking time.** `proverb check` takes 21.3 s, and 20.8 s of it is Core
checking the last function, `resolve`. Everything before it, 54 declarations,
takes 0.16 s. Most stack samples from that time are in the comparison of two
propositions (`proof_kernel::Kernel::equal`), about half of them while each
fact in scope is tried against a goal. Pull requests 441 and 442 fix the two
causes, and with both it takes 3 s.

**Compared with Lean.** [lean/ByHand.lean](lean/ByHand.lean) proves the same
theorem about the same exported code by hand, using nothing of the proof
written in Proverb.

| | Proverb | Lean |
|---|---|---|
| Lines of proof, with the invariant's definitions | 295 | 67 |
| Time to check | 3 s with both fixes | 1 s |

Of the 262 lines of lemmas in Proverb, 94 only open or close a definition or
an `if`, and 21 only move a fact from `a` to `b` where `a === b`. Lean's
automation does both unasked. The rest of the difference is mostly splitting
into cases and instantiating a `forall`, which Lean also finds by itself, and
the missing `exists`. This is one example, and nobody tried to shorten either
proof.

**What a stage needs that is missing**, most important first (main at
`56646dc`):

1. `Vec`, `Box`, maps and files in `std`.
2. A fact about a slice element after it is written, and `final!(out)[i]` in a
   contract. Without them a stage cannot fill an output and prove anything
   about it, so the example answers one lookup per call.
3. Facts from reading a slice of enums (`ts[q]`). They exist for `&[u32]`, so
   the example keeps kinds and names in two slices.
4. A way to turn a run-time slice into the list the specification talks about.
   The example takes the lists as erased parameters, with facts that tie them
   to the slices.
5. `exists`, and propositions declared with cases. `floor` works around both.
6. Smaller ones, each worth a lemma or two here: `linear` over `Int` does not
   cancel `x + d <= l0 + d`; `rewrite` does not feed `linear`; a negated `&&`
   after an early return gives no fact; facts kept in a `let mut` are lost
   where the arms of a `match` meet; `Some(q) # (proof)` is refused; a proof
   argument of the wrong type is the internal error P0907.

### A again, with proof strategies

Written on December 24, on main at `5f21ca89e2`, which has proof strategies
(RFC 0101). [stage/scopes_short.prvb](stage/scopes_short.prvb) is the same
resolver: the code that runs, its contracts and what they mean are unchanged,
and only the proof is written again.

| | First version | With strategies | Lean, by hand |
|---|---|---|---|
| Lines of proof, with the invariant's definitions | 295 | 61 | 67 |
| Lemmas | 43 | 7 | |
| Uses of `rewrite` | 25 | 0 | |

Nearly every proof is now one line of this form, which names the definitions
and lemmas it may use:

```rust
logic fn floor_step(..) -> @(floor(ks, i, q, r)) {
    prove!(_) by |g: Goal| g.search(names!(floor, below, count_next))
}
```

- Checking either version takes under a second. The first took 21.3 s when
  it was written, and nearly all the difference is the faster proof search
  that is on main since.
- The seven broken versions are rejected here too
  (`stage/broken.py <proverb> scopes_short.prvb`).
- Lean accepts the exported proof without axioms, in 5 s. So what a strategy
  finds needs no trust in the strategy, and none in Proverb's kernel.
  Exporting needed two small changes, to state a definition with an `if` in
  the arm of a `match`, and to give Lean the classical `decide!` that Core has
  had since.

What a person still had to find: the invariant (`floor`), how the walk moves
(`floor_step`, `none_step`), and the induction in `count_next`. What went is
opening definitions, taking an `if` apart, and moving facts along equations.

**What a stage needs that is missing**, checked again on the same day:

- `exists` works, and so do the `Int` example of `linear` and a fact from a
  negated `&&` after an early return.
- A `Vec` and facts about a slice after it is written are being built, and are
  not on main. Until then no stage can fill an output.
- Reading a slice of enums (`match ts[q]`) still gives no fact about `ts[q]`.
- `Some(q)` with a `usize` where a proposition wants an `Option<Nat>` is
  refused (P0300), so `found` takes `q` as a `Nat` argument.
- `Some(q) # (proof)` is still refused (P0300).

### A third time: filling a whole table

Written on December 25, on main at `81e16072e`, which can prove things about a
slice after an element of it is written (RFC 0105).
[stage/table.prvb](stage/table.prvb) adds `resolve_all`, the shape a real stage
has: one call fills an output slice with the answer for every use in the
program, and its `gives` says so for each entry.

```rust
fn resolve_all(kinds: &[u32], names: &[u32], out: &mut [usize], ks: List<Nat>, ns: List<Nat>)
    needs(..)
    gives(
        @(final!(out).len() === out.len()),
        @(forall |i: Nat| i < kinds.len() ==> i < final!(out).len()
            ==> nth(ks, 0, i) === 4 ==> answer(ks, ns, i, final!(out)[i])),
    )
```

- It checks in 0.8 s, and nothing is assumed.
- 13 broken versions are rejected: the seven of before, and six that break the
  table, such as leaving out the last entry (`stage/broken.py <proverb>
  table.prvb`).
- The compiled function agrees with a direct reading of the specification on
  every program of up to 8 tokens: 2,015,539 tables with 5,240,402 uses
  ([stage/brute_table.c](stage/brute_table.c)).
- It calls `resolve` for each use, so it takes quadratic time. A real stage
  walks the program once, which the next section does.
- Lean has not checked this one: the exporter covers no `&mut` yet.
- Entries of tokens that are not uses keep what they held. The contract does
  not say so.

About 110 lines are new. 32 of them are four lemmas that say nothing about
names, above all that writing one more element keeps what holds of the earlier
ones (`extend`). They belong in `std`, for every loop that fills a slice.

It ran into five gaps of the compiler, all still there on `81e16072e`:

1. `let p: @(forall ..) = |j, h| ..` in a run-time function can't use a local
   (P0209 "has not captured"), while assigning the same closure to a variable
   can. The lemmas `grow` and `all_below` only work around this.
2. `Some(r - 1)` with `r: Nat` in a logic fn is the internal error P0907.
   `let j: Nat = r - 1; Some(j)` works.
3. A stored proof about a slice can't be used after the slice is written:
   `let o = keep(0, _)` is typed as if it were about the new value (P0200).
4. `v(Some(j))` in a proposition, with `j: usize` and `v` taking an
   `Option<Nat>`, is not supported (P0300). `Some(model!(j))` works.
5. `prove!(forall |j: Nat| j < s.len() ==> s[j] === 7) by |j, h| ..` finds no
   bound for its own `s[j]` (P0312).

### One pass over the program

[stage/onepass.prvb](stage/onepass.prvb) keeps the same contract and gives up
the quadratic time. It goes through the program once, and it needs no memory
besides the output slice: the entry of a declaration or of a `{` holds the last
token before it that still counts there, so these entries are the stack.

- A use follows them back to the first declaration of its name (`find`).
- A `}` follows them back to the `{` it closes and goes on from that one's entry
  (`close`). No token is passed twice by a `}`, since what it passes no longer
  counts.

Results on main at `81e16072e`:

- It checks in 2 s, and nothing is assumed. The specification is that of
  `table.prvb`, word for word.
- 14 broken versions are rejected (`stage/broken.py <proverb> onepass.prvb`).
- It agrees with the direct reading of the specification on the same 2,015,539
  programs ([stage/brute_onepass.c](stage/brute_onepass.c)).
- The time per token stays between 36 and 42 ns from 10,000 to 1,000,000 tokens
  with 16 names and blocks up to 50 deep (gcc `-O3`).
- Size, without comments: 33 lines of specification, about 385 lines in lemmas,
  and 168 lines for the three functions, of which about half are proof steps.
- The same algorithm in Rust is as fast when both go through LLVM (clang and
  rustc): within about 10% on most sizes, on a loaded machine. A Rust version
  with a table by name takes about 7 ns per token where these take 40 to 360 ns
  ([speed/](speed)).
- A use can still be slow: it passes every declaration that is visible, as there
  is no table by name. The next version has one.

The proof turns on one definition, `last(ks, i, r)`: `r` is one more than the
last token before `i` that still counts at `i`. The rest says how each kind of
token changes it. `search` did not find the steps that extend a `forall` over
positions by one more position, so those are written out.

It ran into three more gaps:

6. `let u = lemma(n); u(0, _)` in a logic fn, where the lemma proves a `forall`,
   is refused ("a proof applied to more arguments than it takes", P0300).
   Writing the type of `u` helps.
7. `snap!(0usize)` is not supported (P0300). `let zero = 0usize; snap!(zero)`
   works.
8. In a proof `|j, h| all(j + 1, h)` the `+` is not resolved (P0300), since the
   type of `j` comes only from the statement. `|j: Nat, h|` works.

### With a table by name

[stage/byname.prvb](stage/byname.prvb) is the version a compiler could use. The
slice `now` holds, for each name, the declaration it means at this point, so a
use is one read. The caller gives three slices: `out`, `link` for the undo list,
and `now`, all 0 and longer than the largest name.

- A declaration writes what its name meant before it into its own entry of
  `out`, and enters itself in `now`.
- `link` leads from each declaration and `{` to the one before that still
  counts. A `}` follows it back to its `{` and puts each name back (`close`).

Results on main at `81e16072e`:

- It checks in 1.4 s, and nothing is assumed. What it says about the answers is
  the statement of `table.prvb` and `onepass.prvb`, word for word. As there,
  termination is not claimed.
- 18 broken versions are rejected (`stage/broken.py <proverb> byname.prvb`),
  such as one that forgets a name when its block closes instead of putting the
  outer declaration back.
- It agrees with the direct reading of the specification on the same 2,015,539
  programs ([stage/brute_byname.c](stage/brute_byname.c)).
- It takes 3 to 8 ns per token from 1,000 to 1,000,000 tokens (more when the
  table is much larger than the program). Through LLVM it is as fast as Rust:
  within 20% on 1,000 tokens and 5% on more
  ([speed/compare_byname.c](speed/compare_byname.c)). That holds against the
  same algorithm in Rust and against one with an undo list in a `Vec`.
- Size, without comments: the same 35 lines of specification, 560 lines in
  lemmas, and 231 lines for the two functions, of which about two thirds are
  proof steps. The same algorithm in Rust is about 25 lines.

The proof turns on `holds(ks, ns, name, i, r)`: `r` is the answer for `name` at
position `i`. It moves forward over a token that changes nothing for this name,
and back over a block that is being closed. The loop keeps it for every name of
the table at once.

### Once more, with a shorter proof

[stage/short.prvb](stage/short.prvb) is the resolver with a table by name again:
the same algorithm and the same meaning of a name. Only the way it is specified
and proven differs. Lines without comments:

| | `byname.prvb` | `short.prvb` |
|---|---|---|
| specification | 35 | 29 |
| functions, with their proof steps | 231 | 163 |
| lemmas and imports | 563 | 322 |
| all | 829 | 514 |

It checks in 1.45 s (`byname.prvb`: 1.65 s on the same machine). 19 broken
versions are rejected (`stage/broken.py <proverb> short.prvb`), it agrees with the
direct reading of the specification on the 2,015,539 programs, and its C is not
slower than that of `byname.prvb`.

Removing steps does not shorten such a proof: of the lines of `byname.prvb` only 10
could go one at a time. What did shorten it, the largest first:

1. **A definition is a declared proposition** (`prop`), not a `logic fn` that
   returns a `Prop`. A pattern takes its proof apart and names the parts, and
   writing the parts builds it:

   ```
   let Last::Is @ (_, starts, open, low, none) = h;
   Last::Is @ (_, starts, |p| .., |k, h| .., none)
   ```

   In `byname.prvb` each part taken out was a `let` that repeats the statement and
   opens the definition by search (34 times), each proof built ended with such a
   search (32 times), and 13 lemmas did nothing else.
2. **One number for the depth of blocks**, an `Int`, instead of two counts whose
   differences are compared. That is a simpler specification, so this part of the
   saving is not due to the language.
3. **One general lemma for a write to a slice** (`put`): what is known of every
   other element stays known. `byname.prvb` had a second one for a slice that is
   filled from the front, which is a case of the first.
4. **The writes that all branches share are one function** (`record`) with a
   contract, so that their proof is there once.

What is still long, and why:

- A fact about `x` that is needed about `y`, where `x === y`, is moved by hand
  (`at_equal`, with the property written out): 12 calls.
- Each branch of a loop ends with one assignment for each fact the loop keeps,
  `size = _; links = _; outs = _;`, because the slices were written to.
- In running code a proof cannot be taken apart by a pattern when code follows
  (P0232), and a proof of a declared proposition cannot be written there with its
  constructor (P0300). Both need a lemma that does only that.

### The rules for local names of the real language

[names/](names) states where every local name of Proverb is visible, over the
compiler's own syntax tree, and compares that with the compiler.

The tree is an array in source order, so a name is visible from one index up to
another, and a use means the candidate whose stretch starts last. That gives 24
rules, one for each way to declare a name (a `let`, a pattern of a `match` arm, a
`let` link in a condition, a parameter, a generic, a named result, ..):

- [names/rules.prvb](names/rules.prvb): the rules in Proverb, as one declared
  proposition `Visible(t, d, a, b)` with one arm for each rule, followed by a
  proof of lookup over collected intervals.
- [names/src/scopes.rs](names/src/scopes.rs): the same rules in Rust, so that they
  can be run ([names/src/main.rs](names/src/main.rs)). That the two say the same is
  only read, not proven.

[names/check.sh](names/check.sh) checks the proof, requires ten broken
versions to fail, regenerates the Rust implementation and compares it with
[names/src/lookup.rs](names/src/lookup.rs). The comparison program also feeds
the Rust collector's intervals to this generated implementation. It groups
uses by file, interns names with their requested namespace and compares the
output with the compiler's declaration tokens. The existing exclusions apply.
The generated pass also leaves out uses won by block imports, which have no
local visibility rule. The compiler supplies some namespace and pattern
information. See [HANDOFF.md](HANDOFF.md) for the precise proof boundary.

Results against the compiler's resolver on main at `81e16072e`:

- No difference on 3,006 programs and std: 76,563 uses of local names, and 52,077
  uses of other names, which no rule claims. 7 uses are left out, all in programs
  that are wrong (listed by the tool).
- Mixed-up names: with 3 versions of each program whose names are exchanged at
  random, 7,464 programs: no difference on 504,198 uses of local names (those of
  the plain programs included). The tool leaves out 2,639 uses: of names declared
  twice, of parameters whose bounds became wrong, and in wrong programs.
- An earlier run showed 3 differences, all in `std/lifetime.prvb`. The tool was
  wrong: it took a parameter that nothing uses for a type, and `k` in
  `struct Ref<k: Lifetime, T>` is a value. Looking into it showed a bug in the
  compiler: `Ptr<k>`, `Snap<k>` and `ModelOf<k>` with a lifetime `k` found the
  value, and the program was refused with a message about a limit of the compiler.
- Each of 14 rules broken on purpose shows a difference on
  [names/every_rule.prvb](names/every_rule.prvb), a program that uses each kind of
  declaration (`--rename 200`).
- One bug found in the compiler: a pattern that names an imported variant bound a
  new name (`use Color::Red; match c { Red => .. }` took every colour).

What the rules leave to other specifications: what the name of an item, an import
or a module means, visibility between modules, and the errors. Whether a use wants
a type or a value, and whether a pattern's name is a constant, are inputs here
(`fits`, `fixed`), because they can depend on declarations outside.

One thing differs from the small resolvers above: stretches do not always nest. A
`let` link in a condition is visible from the link to the end of the first block,
but not in `else`, and the name of `h: c` in a chain of `&&` ends in the middle of
such a stretch. An algorithm with one stack of blocks does not cover these.

### B. Lean checks the model and the code

`proverb elab --core` already contains what Lean needs: every proof is a
complete term, and every loop lists its state and its facts.
[lean/export.py](lean/export.py) writes, for each crate:

- the logic, as Lean definitions, and a proved equation that states each one
  readably;
- each running function, as a Lean function that returns, faults (what is
  undefined behaviour in Proverb) or runs out of the steps it was given;
- for each, the theorem that under its `needs` it does not fault, and that
  what it returns satisfies its `gives`. The proof is made of Core's own proof
  terms.

What Lean accepted:

- The resolver: 14 s, no axioms. Eight more small functions
  ([stage/small.prvb](stage/small.prvb)): under 2 s.
- [lean/Eval.lean](lean/Eval.lean) runs the exported function. Its answers are
  the compiled ones on 44,922 lookups (the two print the same hash).
- Nine broken exports ([lean/broken.py](lean/broken.py)), with the code, the
  theorem, a proof or a definition changed, are all rejected.

**What is still trusted:** the exporter (about 900 lines of Python),
[lean/Proverb/Run.lean](lean/Proverb/Run.lean), which says what running means
(200 lines, of which the theorems need no trust), and the step from source to
Core. The Core checker and its proof search are not trusted here. Termination
is not claimed.

**The other way to use it.** Lean does not need the Proverb proof: the
theorem can be proved in Lean about the exported code, as
[lean/ByHand.lean](lean/ByHand.lean) does. Such a proof uses Lean's three
usual axioms, which the exported proof does not. Exporting a function that has
no proof yet would need a mode of the compiler that does not reject it.

**Coverage.** Unsigned integers, `bool`, `Option`, shared slices, `if`,
`while`, `return` and calls. Of the 2,875 function bodies in Core's own test
corpus, 408 are inside that. Most of the rest are generic (1,810) or use
structs, enums or signed integers (498). These are more cases of the same
translation; raw pointers and permissions would need the memory model too.

**Found on the way:** Lean's kernel did not finish within 50 s on the proof term
Core stores for `x + 1` on a `usize`, neither through this exporter nor through the
repository's own `proof-kernel` check. The term names a large numeral with a
`let`, which turns off Lean's fast arithmetic. The exporter puts the numeral
back in place; the compiler could avoid naming it.

### C. Rust

[rust/](rust/src) is a generator that reads the compiler's typed tree after the
program is accepted. It is a Rust crate, and uses the compiler's crates.
[rust/generated/scopes.rs](rust/generated/scopes.rs) is its output, unedited
apart from `rustfmt`:

```rust
/// Resolves the use of `name` at position `i`: walks backwards to the nearest
/// `let` of that name whose block is still open.
/// ..
/// Needs:
/// - `i <= kinds.len()`
/// ..
/// Gives, for the result `r`:
/// - `valid(ks, ns, name, i, r)`
fn resolve(kinds: &[u32], names: &[u32], i: usize, name: u32) -> Option<usize> {
    let mut p = i;
    let mut skip = 0usize;
    while p > 0 {
        let q = p - 1;
        let kind = kinds[q];
        let found_name = names[q];
        let now = passed(kind, skip, i);
        if hit(kind, found_name, name, now) {
            return Some(q);
        }
        p = q;
        skip = now;
    }
    None
}
```

It gives the same answers on all 1,513,672 lookups, optimized and also in a
debug build, where Rust checks the arithmetic the proofs say cannot overflow.

**Coverage**, measured by [rust/corpus.py](rust/corpus.py) on the accepted
programs of `litmus/`, with `unsafe` forbidden:

| Programs | |
|---|---|
| 646 | accepted by the compiler today (of 856) |
| 576 | printed as Rust that `rustc` accepts |
| 203 | of those state a result, and all 203 return it |
| 55 | not printed: the generator names the construct and the line |
| 15 | printed, but refused by `rustc` |

The litmus programs are small and each is about one rule, so this measures how
many features are covered and not how larger code reads.

**Where Rust differs from Proverb:**

- *Borrowing.* Proverb lets a `&mut` place be moved out of and filled again,
  and lets two elements be borrowed when their indices are proved different.
  Rust refuses both (7 of the 15). Stage code would use `mem::replace` and
  avoid the second; `rustc` reports every case, so none is silent.
- *`>>`.* Proverb defines a shift by more than the width, and Rust does not.
  The generator writes `unbounded_shr` unless the amount is a small literal.
  This is the one operator found that would have changed meaning silently.
  Floats were not compared beyond what the litmus programs do.
- *Proofs with effects.* An `if` whose value is a proof can still assign or
  return in its branches. The first version dropped it, and two programs
  returned the wrong result; that is how the comparison of results earned its
  place.

**What is trusted:** the generator (about 2,500 lines) and that Rust's
`Option`, integer methods and comparisons do what Proverb's contracts for them
say ([rust/src/names.rs](rust/src/names.rs) is the whole list).

**Not done:** one `.rs` file per `.prvb` (the output is one file, with a `mod`
per module), closures, `for .. else`, results of several places, C imports,
type parameters only proofs mention, and `Ref`, `using` and raw pointers.

### Or C behind Rust's FFI

The alternative to generating Rust: compile the stage to C with the backend
that exists, and call that. [c/call.rs](c/call.rs) does it for the resolver.
It gives the same answers as the generated Rust on 263,672 lookups. One call
takes 11 ns, against 8 ns for the generated Rust.

- It needs no generator, and Rust's borrow checker has no say.
- The caller needs one `unsafe` wrapper for each entry point.
- [c/shim.c](c/shim.c) is written by hand, because an exported `extern fn`
  takes no slices and no `needs` today (`trust.abi.values`,
  `trust.abi.definition`).
- Only flat data crosses for free. The syntax tree already is one array of
  small structs. The typed tree is made of `Box`, `Vec` and `String`, and
  would have to be converted or turned into tables.

## Running it

Needs a release build of the compiler, and Lean 4.36.0 on `PATH` for B.

```
python3 stage/broken.py ../../compiler/target/release/proverb
lean/check.sh && python3 lean/broken.py
rust/check.sh && c/check.sh
python3 rust/corpus.py rust/target/release/to-rust
```

`stage/brute.c` includes the C of the resolver:
`proverb build --emit c -o scopes.c stage/scopes.prvb`.
`stage/brute_table.c` does the same with `table.c` from `stage/table.prvb`.

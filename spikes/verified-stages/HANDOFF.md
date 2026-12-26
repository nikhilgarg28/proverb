# Handoff: a proven Proverb compiler

This page is for whoever continues the work on verifying the compiler. It says
what the goal is, what exists, what was learned, what the owner has decided and
what is still only a recommendation. [README.md](README.md) has the experiments
in detail, with every number.

Checked on main at `03ba24e69e` (2026-12-26) unless a line says otherwise.

## The goal

The owner wants the compiler itself to be proven or checked: written in
Proverb, one stage at a time, each stage with a proof that its output is valid,
and with something outside Proverb confirming those proofs.

## Where it stands

There is a proven resolver for a small language and a conditional proof of
local lookup for the real language. The compiler uses nothing from this folder.

| Part | State |
|---|---|
| [stage/short.prvb](stage/short.prvb) | The best version. Fills a table with the declaration of every use, for nested blocks and shadowing over two `u32` slices. Proven, 514 lines, one pass over the program. See the proof style here. |
| [stage/byname.prvb](stage/byname.prvb) | The same algorithm with longer proofs (829 lines). This is the one whose speed was compared with Rust: equal |
| [stage/onepass.prvb](stage/onepass.prvb) | One pass without the table by name. Proven, after one small repair in this change |
| [stage/scopes.prvb](stage/scopes.prvb), [scopes_short.prvb](stage/scopes_short.prvb), [table.prvb](stage/table.prvb) | Older versions. **Refused on today's main** because of a compiler bug (below). They pass with the compiler of 2026-12-25 11:30Z |
| [names/](names) | **Start here.** [rules.prvb](names/rules.prvb) defines 24 visibility rules and proves lookup given collected intervals. The [Rust collector](names/src/scopes.rs) is compared with the compiler. Its correctness remains open. |
| [lean/](lean) | Exports Core to Lean, where Lean checks code and theorem |
| [rust/](rust), [c/](c) | Two ways for the Rust compiler to call a stage written in Proverb |
| [loop-writes/](loop-writes) | Three `std` slice loops written with `modified_at`, as examples of the style |

**What the resolver's proof does not cover:** imports, modules, visibility,
paths, the two namespaces, generics, error messages, and termination. The real
resolver (`compiler/crates/resolve`) is about 11,000 lines of Rust. The proof of
`short.prvb` has not been checked by Lean either, because the exporter has no
`&mut` and no declared propositions.

### Original checks for PR 857

- `short`, `byname`, `onepass`, `small` and `names/rules` are accepted. All
  deliberately broken versions of the first three are rejected
  (`stage/broken.py`).
- `names/` was repaired for today's resolver API and run on 2,815 programs of
  this repository. It agrees with the compiler on every local name except one, in
  `std/mem_block.prvb`: `#[repr(align(ALIGN))]` now reads a const parameter of the
  struct it stands on, and the rules let a parameter start at the item. The
  language grew and the rules did not follow. The follow-up below covers this case.
- The Lean export was repaired for `Option`'s new home in `foundation` and for the
  kernel's new certificates of linear arithmetic (`Lin.holds`, RFC 0147). Lean
  accepts the export of `small.prvb` from today's compiler, without axioms, and
  that of `scopes` and `scopes_short` made with the older compiler and its prelude.
- The Rust generator was repaired for today's typed tree (`?` is lowered before it,
  function pointers list `needs`, `foundation` exists). Of 1,111 accepted examples
  in `litmus/`, the compiler as this tool calls it takes 924, and 721 of those come
  out as Rust that `rustc` accepts with `unsafe` forbidden. 216 of them state a
  result, and all 216 return it. `small.prvb` still gives the committed file.
  `rust/check.sh` stops at `scopes.prvb`, which today's compiler refuses.
- `c/check.sh` no longer builds: `c/shim.c` names generated functions by number,
  and the numbers moved. An export of `extern fn` with slices would replace it.
- Not run again: the speed comparison (`speed/`) and the brute-force comparisons
  (`stage/brute*.c`). Their numbers in the README are from 2026-12-25.

## Local lookup after PR 857

The new `Alignment` arm lets a struct const parameter appear in its alignment
attribute. It keeps the scope of other parameters and attributes unchanged.
The original `candidate` and `means` definitions are unchanged.

In [names/rules.prvb](names/rules.prvb), `resolve_all` fills one slot for each
supplied use. Zero means no local candidate. Otherwise the slot holds the
declaration's token index plus one. Its contract relates every slot to
`means` through `answer`. Proverb checks the proof, including writes to the
output slice. Lean has not checked it. Termination is outside the claim.

The proof requires `Collected` for each use. Every row must come from
`Visible`, key matches must imply equal spelling and `fits`, every applicable
interval must be present with a matching key, and starts must be sorted.
The slices must realize the logical index and the token numbers must leave
room to add one. These are caller obligations. No caller has proved them.

`lookup` scans backwards. `Remaining` says that each candidate's start still
occurs on a matching row in the unexamined prefix. A miss preserves this.
At a hit, sorted starts bound every candidate's start by the current one.
Emptying the prefix rules out every candidate. Ends can cross freely. With
U uses and R rows, this baseline can read U × R rows.

## The next step

Prove the collector from the flat syntax tree to `Collected`. Start with a
single rule, proving both that every emitted row is justified and that every
required row is emitted. Then combine rules, prove sorting preserves coverage,
and account for which use positions enter the table. Keep the backwards scan
as a reference for testing a faster implementation.

What to expect:

1. **Stretches do not always nest.** A `let` link in a condition is visible to the
   end of the first block but not in `else`, and the name in `h: c` ends in the
   middle of such a stretch. So one stack of open blocks, which `short.prvb` uses,
   is not enough. An idea, not tried: collect every stretch first, then treat its
   start and end as events and keep, per name, the declarations that are open now.
2. **The input is a real tree.** Use the flat pre-order array of the syntax tree
   (`[Elem]`) plus the file's text. `Elem` needs `repr(C)` to be passed.
3. **Two questions are inputs, not answers:** whether a use wants a type or a
   value, and whether a pattern's name is a constant. Both can depend on
   declarations outside the body (`fits` and `fixed` in `rules.prvb`).
4. **Prove the specification useful.** The comparison in `names/` is what ties
   `rules.prvb` to the language. Keep `scopes.rs` and `rules.prvb` in step: that
   the two agree is only read, not proven.

After local names come, in the order suggested here: lookup outside the body
(two namespaces; locals, then module and imports, primitives, prelude; no
inheriting from parent modules; `use` aliases; `self` and `super`; `cfg` and file
layout), then the rules that only reject programs (clashes, privacy along the
whole path, private types in signatures, cycles, orphans).

## Design

### Search and verify

The owner's idea is to split each stage into a step that searches and a step that
verifies. Two forms, with the same result type
`Checked<src> { out, ok: @(Valid(src, out)) }`, so that a stage can move from the
first to the second:

- **A: search in Rust, check in Proverb.** The check runs at every compile and is
  proven once. Fits type inference and proof search, where finding is hard and
  checking is easy.
- **B: the whole stage in Proverb, proven.** Nothing runs twice. Fits name
  resolution, which searches little.

`Valid` is what a person has to review, in both forms. For types, the check
should not infer: search names the implementation chosen, the check confirms that
it matches and that its bounds hold, that the method order was followed, and that a
literal's default had a reason. The specification has a gap to close first:
`types.primitive` says a literal takes the type "its uses in the function give
it", and no rule says which uses count.

### Fitting into an incremental, threaded compiler

A proven stage should be a pure function from one body and read-only tables to
its answers. The session, the scheduler and the caches stay in Rust. This was
agreed with the work on incremental compiling (PR 461, merged; PR 625, open).

If the reuse of old answers is to be proven too, "nothing I read has changed" must
also cover diagnostics, used imports, local functions, the places of assumptions,
and names that were looked up and **missing**: adding a declaration can change an
answer that found nothing before.

### How the Rust compiler calls a ported stage

- **C, through FFI.** Suits stages with flat data. 11 ns a call against 8 ns for
  generated Rust. Needs a rule change: an exported `extern fn` takes no slices
  (`trust.abi.values`).
- **Generated Rust** ([rust/](rust)). Printed from the typed tree after Core has
  accepted the program; no `unsafe`; private fields for types that carry proofs;
  generated files are committed and CI generates them again and compares. Rust's
  borrow checker refuses some valid Proverb. Accepted RFC 0005 says such an
  exporter writes fixed-width integers for `usize`; this one writes `usize`, which
  needs the owner's decision.

### What to trust

Exporting to Lean removes trust in our checker, kernel and Core rules for the
exported code. It adds Lean, the exporter (about 900 lines of Python) and
[lean/Proverb/Run.lean](lean/Proverb/Run.lean) (about 200). It does not cover
whether a contract says what was meant, the step from source to Core, erasure, or
LLVM.

A compiler that is written in Proverb and checks itself needs an anchor outside:

1. Lean, and a second independent kernel for Lean's proofs, check the compiler's
   proofs at each release.
2. The compiler is built by two unrelated routes with identical output. The Rust
   compiler is kept for this, or Lean runs the exported compiler on its own source,
   as CakeML did.
3. The backend stays trusted and is tested with several C compilers and LLVM.

Separate from this folder, and useful for every program and not only for the
compiler: a proof in Lean that the rules of Core (chapter 13) are sound. None
exists. What stands in its way: that `Exec` implies `Rules` is not proved, and
`Kernel.lean`, `Erase.lean` and `Run.lean` are mostly `partial`, about which Lean
can prove nothing. Elaboration has no Lean reference in CI
(`issues/lean-reference-elaboration.md`), so a contract weakened on the way to
Core would go unnoticed.

## Decided, and only recommended

Decided by the owner:

- The goal above, and porting stage by stage while the pipeline stays in Rust.
- `_` is not made more complex, because of compile time. Heavier search is opt-in
  (RFCs 0101, 0104, 0144). No new kind of function for strategies.
- An impossible arm is written `unreachable(_)`.

Recommended here, **not** decided:

- Form B for name resolution, form A for types and proof search.
- C for stages with flat data, generated Rust for the others, and `usize` in it.
- The three anchors under "What to trust", and proving chapter 13 sound.
- Lean export as something users can run on their own programs. It would need a
  shared Lean package: Core's prelude, `Run.lean` and `std` exported once.
- An RFC that lets an exported `extern fn` take slices.

## Writing proofs that stay short

The first resolver needed 295 lines of proof, its rewrite with strategies 61. What
helped most, in order:

1. State definitions as a `declared prop` and take them apart with
   `let P::Arm @ (a, _, c) = h;` (RFCs 0070 and 0131).
2. Choose simple definitions. Half of a long proof is opening and closing them.
3. Use `modified_at` for what a slice holds after a write.
4. Put a write that several branches share into one function with a contract.
5. Try `by search`, then `by |g: Goal| g.search(names!(definition, lemma))`.

`subst<Nat, i, k>(_, p, h)` moves a fact along `i === k`. A closure after `@` needs
parentheses.

## Compiler bugs and gaps found on the way

Still open, with a program for each in [gaps/](gaps):

- [option_of_usize.prvb](gaps/option_of_usize.prvb): a function that returns
  `Option<usize>` cannot prove a guarantee about `Option<Nat>` (P0312). It worked
  on 2026-12-25 at 11:30Z. This refuses the three older resolvers. It is being
  fixed elsewhere; check before starting on it.
- [option_of_usize_match.prvb](gaps/option_of_usize_match.prvb): the same types in a
  `match`; possibly the same cause.
- [closure_parameter_type.prvb](gaps/closure_parameter_type.prvb): in
  `|j, h| all(j + 1, h)` the type of `j` is not found (P0300). Write `|j: Nat, h|`.

Seen on 2026-12-25 and not tried again: `snap!(0usize)`; a function that returns a
proof by a `match` on a proof (P0300); `Some((n - 1, n))` where
`Option<(Nat, Nat)>` is expected (P0907).

The other gaps that the README lists were fixed between 2026-12-24 and 2026-12-26.

## Related work

- PR 438 brought this folder to main. The later parts are in the pull request that
  adds this page.
- PRs 445 and 455 are earlier spikes of proof strategies. RFC 0101 replaced them;
  they are not meant to be merged.
- Outside: Aeneas (Rust to Lean, arXiv 2609.15648), CompCert4Lean (arXiv
  2611.21084), Axon (arXiv 2605.01660), CakeML.

## Running things

Build the compiler first (`cargo build --release -p proverb-driver` in
`compiler/`, then `proverb std build`). Lean 4.36.0 must be on `PATH` for `lean/`.
Use plain `lean`, not `lake build`: the index it writes takes minutes on these
files.

```
proverb check stage/short.prvb
python3 stage/broken.py <proverb> short.prvb
(cd names && cargo run --release -- <programs..>)
(cd names && ./check.sh)
```

After any change to the kernel's prelude, run `lean/check.sh` again: the exporter
follows Core's format by hand, and it had broken in two places since 2026-12-24.
The Rust generator reads the typed tree, so changes there break it at compile time.

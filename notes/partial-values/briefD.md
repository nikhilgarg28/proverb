# Piece D of partial values: `finish` for structs

Your base is the branch `claude/partial-finish`: pieces A (1178), B (1334) and C (1329) with PR 1187. You are on a new branch made from it, `codex/partial-finish-struct`.

Read `partial.trait`, `partial.finish` and `partial.finish.mut` in `spec/216-proposed-partial-values.md`, and "D. `finish` for structs" in `issues/partial-values.md`.

## Build
1. `Partible::converts`, as the spec writes it. The std implementations prove it with `slot_image`. The derive writes it from the fields' own `converts` or `slot_image`, through the link of piece C.
2. `finish`, `open`, `finish_ref`, `open_ref` and `finish_mut` in `std::partial`, for any `T: Partible`.
3. A `Partible` that is a parameter or is written by hand now has `converts`, so the restriction of piece C (no link for such a field) can go, if the kernel rule allows it without a change. If not, say what is missing and leave it.
4. `finish.accept`, `finish.reject`, `finish-borrowed` and the programs that the plan names pass with the outcome they state. Take them off the list of gaps. Add: a full value with one slot empty refused, a nested and a generic struct, and a loan by `finish_mut` after which the slots are known to be filled.

Another agent builds piece E (arrays and slices) at the same time. Leave `[Slot<T>; N]` and slices to it.

## Limits
- No new trusted function, no Lean axiom, no Core rule and no change to the default proof search. If you think that you need one, stop and say why in your message.
- Nikhil is still deciding how conversions look in general: probably one trait, `Transmute`, in place of the many functions of `foundation::mem`. So build the proofs on the relation `reinterprets<A, B>(x, y)` and keep them in functions of their own. The public functions stay thin, each calling one conversion, so that their names and signatures are easy to change.
- No run-time code: no loop, copy or call in a generated conversion. Test the release assembly or the IR for that.
- Compile time matters: a use of a conversion should cost the same for an array of 4 and of 4,096. Measure it with `proverb check` at 4, 64, 1,024 and 4,096.
- `CLAUDE.md` applies: `qcargo` and `qlake`, never a second copy of a running job, at most 4 build jobs. Don't run the full `test-core-spec-kernel` or the full `lean-compare types`, only your own programs.
- Plain, short English. Say "Nikhil", never "the owner". Work in small commits.
- A new draft PR against `main` with the headings Kind, What authorizes it (RFC 0216, accepted), Expectation and trust changes, Verification. Say which PRs it contains. Don't merge or mark it ready.
- In your last message: the PR, the head, what you ran with its result, and what you are unsure of.

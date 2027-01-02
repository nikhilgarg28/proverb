# Piece E of partial values: `finish` for arrays and slices

Your base is the branch `claude/partial-finish`: pieces A (1178), B (1334) and C (1329) with PR 1187. You are on a new branch made from it, `codex/partial-finish-array`.

Read `partial.slot.convert`, `partial.trait.array` and `partial.finish` in `spec/216-proposed-partial-values.md`, and "E. `finish` for arrays and slices" in `issues/partial-values.md`.

## Build
1. `finish`, `open` and `finish_mut` for `[Slot<T>; N]`, for any `T` and any `N`, 0 included.
2. `finish_mut` for `&mut [Slot<T>]`, which lends `&mut [T]`. When the loan ends, the owner knows that every slot is `Init` with the value that was left. That holds since every `T` written back is a filled slot. Its `&` form too.
3. The derive keeps an array field as an array of slots, `[Slot<T>; N]`, and no longer as one slot around the array, if the spec's `partial.derive` says so for that field. `partialField` of piece C accepts both.
4. `[T::uninit(); N]` for a parameter `N`, as the plan describes.
5. `finish-array.accept`, `finish-array.reject`, `finish-slice` and `finish-empty` pass with the outcome they state. Take them off the list of gaps. Add: an array filled in a loop over a parameter `N`, then finished, and the same over a slice.

Another agent builds piece D (`Partible::converts` and `finish` for structs) at the same time. `[Partial<T>; N]` needs its `converts`: leave that for the end, and say so if D isn't there yet. In `std/partial.template`, touch only what you need, to keep the join easy.

## Limits
- No new trusted function, no Lean axiom, no Core rule and no change to the default proof search. If you think that you need one, stop and say why in your message.
- Nikhil is still deciding how conversions look in general: probably one trait, `Transmute`, in place of the many functions of `foundation::mem`. So build the proofs on the relation `reinterprets<A, B>(x, y)` and keep them in functions of their own. The public functions stay thin, each calling one conversion, so that their names and signatures are easy to change.
- No run-time code: no loop, copy or call in a generated conversion. Test the release assembly or the IR for that.
- Compile time matters: a use of a conversion should cost the same for an array of 4 and of 4,096. Measure it with `proverb check` at 4, 64, 1,024 and 4,096.
- `CLAUDE.md` applies: `qcargo` and `qlake`, never a second copy of a running job, at most 4 build jobs. Don't run the full `test-core-spec-kernel` or the full `lean-compare types`, only your own programs.
- Plain, short English. Say "Nikhil", never "the owner". Work in small commits.
- A new draft PR against `main` with the headings Kind, What authorizes it (RFC 0216, accepted), Expectation and trust changes, Verification. Say which PRs it contains. Don't merge or mark it ready.
- In your last message: the PR, the head, what you ran with its result, and what you are unsure of.

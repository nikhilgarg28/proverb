# RFC 0067: Core writes a place that holds a value

- **Status:** draft
- **Issue:** issues/replace-in-place.md
- **Supersedes:** none

## Summary

Core gains one right-hand side, `replace(&mut p, o)`. It evaluates `o`,
writes it into the place `p`, which must hold a whole value, and has the
value `p` held before as its own. `x := replace(&mut p, o)` therefore moves
the old value into `x`; Core itself still never drops. Elaboration lowers
`v[i] = e`, `v[i].f = e`, and a write to a payload binding of a `match` on a
`&mut` enum through it, and then ends the old value as it ends any value.

Accepting this RFC adds `core.check.replace` and revises
`core.syntax.statements`, `core.check.element` and the run-time table of
chapter 13. No surface rule changes: `values.element.move` already says
that `v[i] = e;` drops the old value and puts `e` in its place, and that
overwriting a linear element is an error.

The owner chose a Core form over lowering through `std::mem::replace` on
2026-12-12 in the thread "Port erasure and codegen to new Core" (decision
R1 of the issue). The rule, its Lean model, the Rust checker, erasure and
elaboration are built on `claude/project-thread-ql41c5`; what was run is
listed under Unresolved questions.

## Motivation

```
fn main() -> u32 {
    let mut a: [u32; 3] = [1, 2, 3];
    a[1] = 5;
    a[1] + a[0]
}
```

Before this RFC the chapter 13 path refused `a[1] = 5` ("an assignment
through this place is not supported yet"). Core's `:=` needs a moved-out
target, and an element is never moved out, so an element could only change
by a call that takes it by `&mut` (`core.check.call.part`). The same held
for a payload binding of `match o { Some(x) => x = 5, None => {} }` with
`o: &mut Option<u32>`. Lowering through a call of `std::mem::replace` works
but costs a call and a copy through the type record in development builds,
states the new content only through the callee's contract (one more search
step per write), and makes assignment depend on a library function.

## Design

```
var a: [u32; 3];
a := [1, 2, 3];
var o: u32;
o := replace(&mut a[1; t], 5);      // o = 2; a's content is [1, 5, 3]
```

`replace(&mut p, o)`:

1. evaluates `o`, as an operand of any right-hand side;
2. then needs `p` whole, of a sized type that is not a permission or a
   logical value, not a static, and writable (no hold in force forbids the
   write, `core.check.hold`); `o`'s type converts to `p`'s type;
3. has `p`'s content at that point as its value, and leaves `p` holding
   `o`'s value, exactly as the write a call makes through `&mut p`
   (`Writes`): for an element, the parent's list with that element changed
   (`List.modify`), for a payload fixed by `case &mut`, the enclosing value.

`o` is evaluated first so that the old value is the one after any move `o`
makes; a value moved out of `p` itself would make `p` not whole and the
form is rejected. At run time it reads `p`'s cells, then stores `o`'s.

Elaboration: an assignment whose target is a local or a field path of one
keeps today's lowering (drop the old value, then `:=` into the moved-out
place). Any other target (an element, a place under one, a payload) lowers
to `t := replace(&mut p, o)` into a fresh temporary `t`, which is then ended
as a local is: dropped if its type has drop glue, rejected by Core if it is
linear (P0311, as for a field). The old value is dropped after the write.
Nothing can observe the order: the assignment holds `v` by `&mut` until it
ends, and the old value no longer refers to `v`.

## Rules

| Rule | Examples |
|---|---|
| `core.check.replace` | `litmus/core-semantics/element-replaced.accept.prvb`, `litmus/core-semantics/payload-replaced.accept.prvb` |

`core.check.element`, `core.syntax.statements` and the run-time table change
only to name the new form; their existing examples stand.

There is no source rejection example of `core.check.replace` itself. Every
way a source program could break it is rejected earlier by a surface rule:
writing through `&` (P0206), a moved element (`values.element.move`), a
place in use (`values.alias`), a linear old value (P0311, reported by Core's
end of the temporary as for a field, `litmus/values-element/assign-linear-element.reject.prvb`).
Its rejections are Core programs, generated from the Lean model's cases
(`KernelLitmus.replaceCases`) into `litmus-chapter13/`: the element beside
the one written keeps its value, the value is the old element, a moved-out
place is not replaced, and the operand must have the place's type.

A source example that proves a fact about the new element
(`prove!(a[1] === 5)` after `a[1] = 5`) does not build yet: proof search
does not compute an element of a written list. That is a search gap, not
part of this rule.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | The new content is stated directly; facts about the old version of `v` stay about the old version, as after a call through `&mut v[i]` |
| Ownership and permissions | Core never drops; the old value is owned by the target of `:=`, and elaboration ends it. Permissions and logical values are never replaced |
| Erasure and runtime behavior | A load of the old cells, then a store; no call |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | None new: a linear old value is P0311 as for a field |
| Trust model and Lean model | One rule in `RValOk` (Lean `Rules.lean`), its executable checker (`Exec.lean`), run step (`Run.lean`) and erasure (`Erase.lean`); Rust mirrors it |

## Alternatives

- **Lower through `std::mem::replace` by language item.** No Core change.
  Costs a call and a copy through the type record per write in development
  builds, one more proof-search step per write, and a dependency of
  assignment on the library. Rejected by the owner.
- **Let `:=` write an initialized element after a drop.** Needs a moved-out
  state for an element, which `core.check.element` rules out and which the
  content model (a list) cannot express without a hole.
- **A helper function per element type, written by elaboration.** Costs a
  function per type, with the same call costs.

## Prior art

Rust's MIR has `DropAndReplace` (now `Drop` with a replace target): drop the
old value in place, then write. Proverb writes first and drops after,
because a drop in place would need the element moved out.

## Unresolved questions

None. Built and run on `claude/project-thread-ql41c5`: the Lean kernel
litmus (7 new cases), the Rust core tests against the exported corpus, the
erasure and run differential checks against the Lean model, and source
programs writing array, slice, struct-under-element and payload places,
run end to end.

# Erased functions in place of permission steps

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0023 on 2026-12-09, recorded on PR #127
- **Blocks:** RFC 0023; stage C of [core-conformance-stages](core-conformance-stages.md), which lowers the deed rules
- **Rules:** `fn.erase`, `fn.erase.signature`, `fn.erase.body`, `fn.erase.call`, `fn.erase.generated`, `core.check.erase`, `logic.fn.kinds`, `logic.fn.step.results`, `logic.fn.step.calls`, `core.syntax.steps`, `core.check.step`, `core.syntax.functions`, `core.check.call`, `core.check.enter.pinned`, `perm.fungible`, `perm.fungible.same.kind`, `mem.trusted`, `mem.containers.release`, `logic.unfold.checked`

## Question

[RFC 0023](../design/rfcs/0023-erased-fns.md) replaces permission steps
with functions marked `#[attr(Erase)]`, which the compiler checks and whose
calls it removes. The owner chose the explicit marker over inferring
erasure (2026-12-09). Six choices remain.

| # | Question | Options | Recommended |
|---|---|---|---|
| E1 | How is the marker spelled? Blocks the parser and every declaration of the deed rules | `#[attr(Erase)]`, an attribute of the macros RFC's form, open to every package. Or a keyword, `erased fn` | `#[attr(Erase)]`: no new keyword, and the attribute table already exists in RFC 0018 |
| E2 | May an erased body recurse? Blocks nothing now; the deed rules and memory primitives do not recurse | No recursion: the erased call graph, a trait member standing for each implementation, has no cycle. Or recursion with a measure, as `logic.fn.total` allows a logic fn, checked in the core by a decreasing proof at each recursive call | No recursion for now; a measure can be added by a later RFC when a library needs it |
| E3 | May a logic fn call an erased function? Blocks `logic.fn.kinds` | No: a term contains no action. Or yes, inside a proof only | No |
| E4 | How do memory steps that take a runtime `Ptr`, and `Allocator::free`, become erased? Blocks redeclaring chapter 9 | The step takes the logical address `p.addr` in place of the pointer. `Allocator::free` stays a runtime member, or becomes an erased member so a bump arena's release costs nothing | `p.addr`; `Allocator::free` left to the memory RFC, running a call until then |
| E5 | May an erased function borrow a root by `&`? Blocks `Fungible::same` over roots | Yes: a shared borrow cannot spend, abort or write. Or no root at all | Yes |
| E6 | What type does a permission passed by `&mut` come back at? Blocks `core.check.call` | The type the signature names for it, or its own where none is named. Or always its own type, with a type change only by value | The signature's type, as `split` by `&mut` needs |

## What it blocks

Stage C of core conformance would otherwise lower the deed rules into the
core's `step`; with this RFC they are calls.

## Log

### 2026-12-09

Raised with RFC 0023. The owner asked whether permission steps could be
ordinary functions, then chose an explicit marker checked by a
conservative rule over erasure inferred from a body.

A fresh review of the draft (2026-12-09) found that trait members let
recursion back in past a "declared before" rule, that accessors, statics,
closures, function addresses and drop glue could run code from an erased
body, and that `!` results, memory steps over runtime pointers and `&mut`
type changes were not covered. The rules now forbid a cycle in the erased
call graph, with a member call standing for each implementation, and the
body rule names each channel. E4 to E6 were added.

The owner took every recommendation (2026-12-09): E1 `#[attr(Erase)]`;
E2 no recursion for now; E3 a logic fn calls no erased function; E4 memory
steps take `p.addr`, `Allocator::free` left to the memory RFC; E5 a root
may be borrowed by `&` only; E6 a permission passed by `&mut` comes back
at the type the signature names. The RFC stays `proposed` until the owner
records its acceptance.

### 2026-12-09, accepted

The owner accepted RFC 0023 (2026-12-09, 01:45 UTC). Its rules bind; the
build lowers the deed rules to erased calls on PR #126.

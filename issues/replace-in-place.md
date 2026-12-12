# Writing a place that holds a value in Core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's choice of a Core form (B), recorded below
- **Blocks:** nothing
- **Rules:** `core.check.replace`, `core.check.element`, `core.syntax.statements`

## Question

How does `v[i] = e` reach Core, which changed an element only through a
call taking it by `&mut`
([RFC 0067](../design/rfcs/0067-replace-in-place.md))?

- A: elaboration calls `std::mem::replace` by language item, then drops the
  old value.
- B: Core gains a form that writes a place holding a value and yields the
  old one.
- C: elaboration writes a helper function per element type.

## Log

### 2026-12-12, owner chooses B

Asked in the thread "Port erasure and codegen to new Core", with A
recommended first. The owner asked for A's downsides (a call and a copy
through the type record per write in development builds, one more search
step per write, assignment depending on std) and whether B removes them
and helps beyond arrays (payloads through `case &mut`, `replace` and `swap`
bodies). The recommendation moved to B, and the owner chose B.

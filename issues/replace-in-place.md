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

The thread then said it would build the choice at once ("Building it now"),
before this record existed. The build is on `claude/project-thread-ql41c5`
and waits for this record's acceptance before it reaches `main`.

### 2026-12-12, fresh review

A fresh review found ten points. Fixed in the record and the build: a write
to one element now ends `case` facts about any element it may be
(`core.check.case`; the gap predated this RFC, through calls); the
writability condition and the exclusion of logical types are stated as
built; the rule ends in `Writes`; `replace` is listed where permissions
move (`core.ctx.own`, `core.ghost.homes`); generic elements erase in shared
bodies; the Rules table lists every revised rule; the drop order is stated
in `values.element.move`; the order of evaluation is stated.

### 2026-12-13, acceptance

The owner accepted RFC 0067 on 2026-12-13, after its build had landed on main.

# 233. Proposed: Fallible `using` heads

**Proposed text for [RFC 0233](../design/rfcs/0233-fallible-using-heads.md).**

r[ops.using.head.try]
A head component may be a postfix `?` on a `Result` or an `Option`. It propagates by `ops.try`. Its success payload supplies the place to enter, directly for a place-designating reference and through `ops.using.head.owned` for an owned scope. A failed head skips every entry of its `using` block. The value returned by `enter` can be propagated by writing `?` on its binding in the body.

r[ops.using.head.owned]
A call, a postfix `?` expression or a parenthesized struct literal that produces an owned scope as a head component initializes an unnamed local for that value. The block enters it as it would a named local, using mutable storage if an exclusive hold is required. It drops the local as an ordinary owned local after the block's scope exits and hold releases. A head failure before entry cleans up only the locals already initialized. Other computed values still need an explicit binding where they do not designate a place. A value of a type that is `!Discard` cannot be an owned head. Bind it with `let` so it can be consumed by name. All drops require the ordinary permission and ownership checks.

## Head evaluation and cleanup

r[ops.using.order.holds]
Before evaluating the next component, hold this component's place and borrow its `Holds` exclusively. A later head cannot use that permission or make a conflicting access to that place. A lock that holds `Suspend` therefore cannot precede a head that needs `&mut Suspend`. The head that needs `&mut Suspend` may run first. Begin periods and enter left to right after all holds are in place.

r[ops.using.head.permissions]
Choose `Needs`, `NeedsMut` and `Holds` by the rules of a call when the component's place is held, before evaluating the next head. Entry and exit use the selected bindings. A later head cannot supply a missing permission or use up a selected permission and replace it with a new binding of the same type.

If a component fails, skip the remaining components. No period of this block
begins and the block runs no entry, body or exit. Cleanup releases the
unentered holds and drops initialized owners in reverse declaration order.
The propagation destination, any crossed outer scopes, and linear values
follow `ops.try.control`, `ops.try.cleanup` and `ops.try.linear`.

When control leaves the body, apply the usual cleanup for body locals and
permissions. End periods, call the required exits right to left with what
they kept, and release the holds. Drop owned head locals in reverse
initialization order after the releases. This includes fallthrough, return,
break, continue and propagation out of the body. Abort follows `ops.abort`.

## Proofs and references

The unnamed place supports the ordinary initializer facts and, for `?`,
the continuing branch fact about the operand and payload. Entry adds the
usual `entered` fact about the entry snapshot and the value bound by the
pattern. Source proofs can use the consequences of these facts through
named values. Naming the owner or its snapshot requires an explicit binding.
An exclusive write follows the usual snapshot rules.

Under RFC 0227, uses in `enter`, `exit` and cleanup count for `refs.end` and
`refs.use`, including a destructor's `Ends`. A reference into an owned head
ends within the owner's lifetime. A borrow of a computed expression in the
head keeps its source extent, including any extension allowed by a written
`let`. The generated owner does not extend that borrow.

## Proposed patches

| Existing rule | Proposed revision |
|---|---|
| `ops.using` | Include owned scope heads. A shared or exclusive hold for the body and the facts given by entry follow the existing rules for the selected place. |
| `ops.using.head` | Keep the outer tuple as a list of places to enter. Evaluate components left to right. An owned component supplies a fresh place. Keep the existing separation check between the places entered. |
| `ops.using.order` | Hold each component’s place and `Holds` before evaluating the next. Complete all holds before the first entry. A head failure runs no exit for this block. |
| `ops.using.needs`, chapter 150 | Choose permissions together with the component’s hold. Entry and exit use the selected bindings. |
| `ops.try`, `ops.try.linear`, chapter 6 | Apply unchanged during head evaluation, including cleanup of any initialized head owners in scopes the propagation leaves. |
| `ops.using.period.one`, chapter 145 | Evaluate heads before beginning periods. Preserve the existing ordering of period ends, exits and hold releases. Drop owned head locals after releases. |
| `syntax.expr`, chapter 30 | The existing head expression grammar already covers the spelling. No production changes. |
| `refs.end`, `refs.use`, chapter 227 | Apply the RFC 0227 rules to actual uses of references in head evaluation, entry, exit and drop. The unnamed owner does not extend unrelated borrowed temporaries. |

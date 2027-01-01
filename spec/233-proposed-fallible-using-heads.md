# 233. Proposed: Fallible `using` heads

**Draft text for [RFC 0233](../design/rfcs/0233-fallible-using-heads.md).**

r[ops.using.head.try]
A head component may be a postfix `?` on a `Result` or an `Option`. It propagates by `ops.try`. Its success payload supplies the place to enter, directly for a place-designating reference and through `ops.using.head.owned` for an owned scope. A failed head skips every entry of its `using` block. The value returned by `enter` can be propagated by writing `?` on its binding in the body.

r[ops.using.head.owned]
A call, a postfix `?` expression or a parenthesized struct literal that produces an owned scope as a head component initializes an unnamed local for that value. The block enters it as it would a named local, using mutable storage if an exclusive hold is required. It drops the local as an ordinary owned local after the block's scope exits and hold releases. A head failure before entry cleans up only the locals already initialized. Other computed values still need an explicit binding where they do not designate a place. All drops require the ordinary permission and ownership checks.

## Proposed patches

| Existing rule | Proposed revision |
|---|---|
| `ops.using` | Include owned scope heads. A shared or exclusive hold for the body and the facts given by entry follow the existing rules for the selected place. |
| `ops.using.head` | Keep the outer tuple as a list of places to enter. Evaluate components left to right. An owned component supplies a fresh place. Keep the existing separation check between the places entered. |
| `ops.using.order` | Complete head evaluation and holding before the first entry. A head failure runs no exit for this block. The relative timing of selection and protection of earlier existing places is open. |
| `ops.try`, `ops.try.linear`, chapter 6 | Apply unchanged during head evaluation, including cleanup of any initialized head owners in scopes the propagation leaves. |
| `ops.using.period.one`, chapter 145 | Evaluate heads before beginning periods. Preserve the existing ordering of period ends, exits and hold releases. Drop owned head locals after releases. |
| `syntax.expr`, chapter 30 | The existing head expression grammar already covers the spelling. No production changes. |
| `refs.end`, `refs.use`, chapter 227 | Apply the RFC 0227 rules to actual uses of references in head evaluation, entry, exit and drop. The unnamed owner does not extend unrelated borrowed temporaries. |

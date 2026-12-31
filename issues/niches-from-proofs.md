# Does an enum use a bound in a proof field with nothing declared?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0219, accepted 2026-12-31
- **Blocks:** [milestone 3 of the build](spare-values-build.md)
- **Rules:** `layout.spare`, `layout.spare.read`, `const.eval.order`, `core.check.const.order`, `core.check.const.value`, `core.check.spare`, `mach.value`, `syntax.attr`, `mod.spec.fields`

## Question

Is [RFC 0219](../design/rfcs/0219-niches-from-proofs.md) accepted? `Option<Nanos>` takes 4 bytes for
`struct Nanos { nanos: u32, ok: @(nanos < 1_000_000_000) }`, with no attribute, and RFC 0212's `#[spare(..)]` goes.

**Recommendation:** accept it. A declaration is so rare that almost nobody would write one, and their types would stay
larger than they need to be. The price is that rewording a proof field can change the size of an enum.

## Log

### 2026-12-31, project chat, 00:03Z to 00:18Z

The owner asked whether "we need any annotation or could we derive something from proofs ourselves". To the proposal to
derive the values: "I think so - we already arrange struct
layouts ourselves so that risk of silent size change is already there. I'm worried about the other way around - it's
such a rare thing that no one will do this and will leave optimization behind." And: "we don't need to do proof search -
we just look at fields of struct and see if any places a bound on value of other field(s)."

The owner then asked whether an annotation "would still make sense", "so that the programmer can assert something". To the
proposal to leave it out, since a second proof field and a proof of the size do the same: "yep sg".

### 2026-12-31, project thread, 04:33Z

The owner accepted the RFC: "Sounds good - I accept the rfc".

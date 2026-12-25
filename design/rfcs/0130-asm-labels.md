# RFC 0130: Labels in asm code

- **Status:** accepted
- **Issue:** issues/asm-code.md
- **Supersedes:** none

## Summary

RFC 0121 gave asm code labels and jumps, and took the spelling `'next` from RFC 0097, which is about
labels in ordinary code. The owner decided on 2026-12-25 that RFC 0097 stays proposed for now and
that only the labels of asm code are built. This RFC gives asm code what it needs by itself:

- the token `'next`;
- names for the entries of a label's `needs`;
- a warning, no longer an error, for a label that nothing names.

Accepting it changes the accepted rules `asm.label`, `asm.label.facts` and `asm.block`, and turns two rejected
examples into accepted ones. Nothing here has been built or run.

## Motivation

A fact that a label asks for often has to be used by hand after it, and an unnamed one cannot be:

```
fn cap(x: u64) -> (r: u64) gives(@(r < 10)) {
    asm x86_64 [rax = x] {
        cmp(rax, 10);
        jb('end);
        mov(&mut rax, 0);
    'end: needs(@(matches!(rax, Set(_))), low: @(rax.get() < 10))
        prove!(rax.get() < 10) by low;
        rax.get()
    }
}
```

An unused label harms nothing. A label is often written before the jump to it, or stays while a jump
is taken out to try something, and an error stops the program from running meanwhile. Every other
unused name is a warning.

## Design

`needs` after a label is what it is on a function, except that every entry is erased, since a label
emits no instruction and a runtime value would need a move that nobody wrote. So an entry is a proof
or an erased value of another type that a function's `needs` may have, such as a permission. It is
owned, it may have a name, and a later entry may depend on an earlier one. The name is in scope
after the label, so a jump back may use it and a jump forward to the label may not:

```
    jb('end) # (_, _, low);       // reject: `low` is not in scope before `'end`
```

A permission as an entry moves from the way in to the code after the label, and then the code around
the block does not have it any more. What a conditional jump gives the label is evaluated and moved
only where it jumps, so the line that follows still has all of it:

```
'next: needs(@(matches!(rcx, Set(_))), p: Ticket)
    dec(&mut rcx);
    jne('next) # (_, p);          // accept: the next round gets `p`
    spend(p);                     // accept: where the jump is not taken, `p` is still here
```

A label with a `needs` gets no warning when nothing jumps to it: it still states what holds there.

## Rules

`syntax.asm.label` is new. The others are revised, `syntax.asm` only to say "label" for "lifetime". `asm.exact`
is listed for the revisions of other chapters that follow it: they name `syntax.rust` now and no rule
of chapter 97.

| Rule | Examples |
|---|---|
| `syntax.asm` | `litmus-packages/asm-code/label-beside-a-character.accept.json`, `litmus-packages/asm-code/label-is-a-keyword.reject.json` |
| `syntax.asm.label` | `litmus-packages/asm-code/label-beside-a-character.accept.json`, `litmus-packages/asm-code/label-is-a-keyword.reject.json` |
| `asm.label` | `litmus-packages/asm-code/label-names-a-need.accept.json`, `litmus-packages/asm-code/label-unused.accept.json`, `litmus-packages/asm-code/label-without-its-jump.accept.json`, `litmus-packages/asm-code/label-asks-for-a-runtime-value.reject.json` |
| `asm.label.facts` | `litmus-packages/asm-code/label-names-a-need.accept.json`, `litmus-packages/asm-code/label-need-named-before-it.reject.json`, `litmus-packages/asm-code/label-passes-a-permission-on.accept.json` |
| `asm.exact` | `litmus-packages/asm-code/big-number-add.accept.json`, `litmus-packages/asm-code/carry-lost.reject.json` |
| `asm.block` | `litmus-packages/asm-code/label-passes-a-permission-on.accept.json`, `litmus-packages/asm-code/label-took-the-permission.reject.json` |

Two examples of RFC 0121 that were rejected are accepted now:
`litmus-packages/asm-code/label-unused.accept.json` and
`litmus-packages/asm-code/label-without-its-jump.accept.json`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. A label is no value, and its entries are in no signature. |
| Contracts, logic and proofs | A label's `needs` reads as a function's. What a label knows does not change for proofs. |
| Ownership and permissions | A permission may be handed to a label. Before, a permission was carried only by a kept binding. |
| Erasure and runtime behavior | None: a label and its entries emit nothing. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | A warning for an unused label, in the words of the other unused names. |
| Trust model and Lean model | No new trust. The Lean proof of `asm.label.facts` (PR 686) covers proofs. Entries that move are added to it before they are built. |
| Labels in ordinary code (RFC 0097, proposed) | It has the same spelling and the same form of `needs`, and stays free to differ. Its own token rule covers ordinary code only. |

A permission whose type differs in an index from the entry's has to get the right type before the
label or the jump, as at a call without a list.

## Alternatives

- **Wait for RFC 0097.** Asm code with loops could not be built until ordinary labels are decided.
- **Names without a quote, `next:`.** `jne(next)` would then read as a variable, and a label could
  hide one.
- **Keep the error for an unused label.** It finds a forgotten jump, and so does a warning.
- **Propositions only.** Then a permission needs a `let mut` that each way in assigns.

## Prior art

Rust spells loop labels `'next`, and warns of an unused one. Typed assembly languages give each
label a type that says what every jump to it has to bring.

## Unresolved questions

None. The token and the warning are built first, with labels and jumps, then
entries that move, after their proof in the Lean model.

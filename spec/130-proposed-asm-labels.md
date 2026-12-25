# 130. Proposed: labels in asm code (RFC 0130)

**This chapter belongs to [RFC 0130](../design/rfcs/0130-asm-labels.md), which is not accepted.**
It gives the labels of [asm code](121-proposed-asm-code.md) a token of their own, names for what a
label asks for, and a warning in place of an error for a label that nothing names.

r[syntax.asm.label]
In asm code a label is `'` and a name directly after it, with no `'` directly after the name:
`'next` is a label, and `'n'` is a character. The name is not a keyword and not `_` alone. A label
stands where `syntax.asm` and `asm.label.table` have a `lifetime`, and nowhere else.

```
'next: needs(@(i < xs.len()), left: @(rcx.get() + i === xs.len()))
    jne('next);
```

## Revised rules

`asm.label`, revised: "a list of propositions" reads "a list of entries as a function's `needs` has
(`fn.contract.entries`), each owned, with no `&` or `&mut`, and of a type that is erased whatever
its type arguments are". An entry may have a name, and a later entry may depend on an earlier one.
An entry may not read a place that the way in moves into another entry: it reads that entry by its
name. A label that nothing names is no longer an error. It is reported with a warning, as an unused
name is, unless its name begins with `_`, it has a `needs`, or what `cfg` leaves out has a jump to
it or a table with it. A label that no path from the start reaches stays an error, so one that only
a jump under a `cfg` reaches still has the same `#[cfg]`.

`asm.label.facts`, revised: "It does so with `_`" is said of the entries that are proofs. Any other
entry is found by exactly its type (`fn.contract.find`), or given after the `#` of a jump that names
the label, and is moved into the label. The line above a label and a jump through a table have no
list, so there it is always found by its type.

What a jump's list holds for the label belongs to the way into the label. It is evaluated, and what
it uses is moved, only where the jump is taken. The line that follows a conditional jump has
everything as it was before that part of the list. What a way in moves counts as changed on that
path, so after the label it is known only as the entry.

The name of an entry is in scope after the label and nowhere before it. A jump back to the label may
use it, for the entry as the code there still holds it.

`asm.block`, revised: what "its logical code assigns, takes by `&mut` or moves out" reads "its
logical code or a way into a label assigns, takes by `&mut` or moves out".

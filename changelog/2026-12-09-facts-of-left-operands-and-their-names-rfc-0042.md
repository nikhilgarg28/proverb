# Facts of left operands, and their names ([RFC 0042](../design/rfcs/0042-operand-facts.md))

2026-12-09

- In a chain of `&&`, `||` or `==>`, each operand is checked knowing the
  operands before it: true for `&&` and `==>`, false for `||`
  (`logic.facts.flow`, now covering `==>`).
- `(h: c)` names an operand other than the last: `h` proves `c` (`!c`
  for `||`) in the later operands of its chain and nowhere else. A
  guarded branch gets the whole condition's proof through `if g: c`,
  and names a part with `prove!` (`logic.facts.flow.named`).

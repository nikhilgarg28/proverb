# `let` takes a proof apart in any function (RFC 0131, accepted, being built)

2026-12-25

- `let Within::Is @ (low, high) = h;` may stand in a function that produces a
  value, also one that runs, if the proposition has one arm without witnesses
  (`logic.prop.match.let`). Before, the code after it had to produce a proof.

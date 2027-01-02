# Moves on some paths only (owner decisions)

2026-12-09

- `values.match.move`: a by-value `match` on a value that is not plain
  moves it in every arm once one arm does; an arm drops the payload it does
  not bind when the arm ends (K2 of RFC 0034's issue, decided 2026-12-09).
- `values.open.join`: an owned local that is not plain, moved on some paths
  and whole on others, is dropped at the end of each path that has it
  whole, instead of being rejected. There are still no run-time drop flags;
  a value is dropped at the end of the branch rather than of the scope.

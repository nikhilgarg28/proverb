# Function pointers

2026-11-29

- `fn(..) -> R` is a type: the address of a function, with no contract.
  (`fn.pointer`)
- A C-ABI function is declared `extern fn`, and `extern fn(..) -> R` is the
  type of its address. Before, a function "may be exported" with no syntax.
  (`trust.abi`, `fn.pointer.extern`)

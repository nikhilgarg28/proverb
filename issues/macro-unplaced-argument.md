# An argument the template never places

- **Kind:** decision
- **Status:** open
- **Rules:** macro.use.call, macro.use.expansion

## Question

A macro whose template never places its parameter `e: Expr<u32>` is used with `true` for it. `macro.use.call` checks a use as a call of a generic function with the macro's signature would be, which rejects the use. `macro.use.expansion` says a use is accepted exactly when the code it generates is accepted, and that code does not contain the argument, which accepts it. Which holds?

## Options

- **A. Checked as a call.** Every argument is checked against its parameter, placed or not. `macro.use.expansion`'s "exactly when" becomes "only when": a use is rejected when its expansion is, and also when an argument does not fit its parameter. This is what the compiler's cheap path does, and what a reader of the signature expects.
- **B. Expansion decides.** An argument the template does not place is not checked. Signatures stop saying what a use must give.

The Lean model (`lean/Proverb/MacroLitmus.lean`) finds these uses: every use its cheap check rejects and expansion accepts is one of them.

## Log

### 2026-12-03

Opened from the Lean model of macro uses.

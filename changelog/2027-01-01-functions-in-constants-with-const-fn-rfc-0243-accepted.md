# Functions in constants, with `const fn` (RFC 0243, accepted)

2027-01-01

- Constants and statics may call functions marked `const fn`, as in
  `static NEXT: Atomic<u64> = Atomic::new(0);`, and `[const { e }; N]` makes
  each element by itself (`const.fn`, `static.made`, `types.array.repeat.const`).
- The core accepts such a run only if the function stands on its own
  (`core.check.run`). That it returned what the compiler says is trusted
  (`trusted.evaluator`). Other constants stay literals that the core checks.
- It isn't built yet.

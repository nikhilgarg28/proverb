# A function pointer type has the `needs` and `gives` of the function, and a call through it passes entries after `#`

- **Aliases:** —
- **Date (UTC):** 2026-12-25 08:34Z
- **Rules or area:** `fn.pointer`, `fn.pointer.from`, `fn.pointer.call`, `syntax.type`
- **Source:** the owner, in the thread "Make needs and gives plain sugar", asked to choose between `fn(u32, &Abort) -> u32` called `t(1, &a)` and `fn(u32) -> u32 needs(&Abort)` called `t(1) # (&a)`: "I prefer the latter - i.e. don't special case pointers."
- **Serves:** P10
- **Recorded in:** [chapter 135](../../spec/135-proposed-contracts-as-parameters.md), RFC 0135 (proposed)
- **Audit:** —

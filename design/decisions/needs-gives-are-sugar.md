# `needs` and `gives` are sugar for a longer parameter and result list; their entries must be `Fungible`, and the language treats them consistently with parameters and results in every other regard

- **Aliases:** —
- **Date (UTC):** 2026-12-25 07:03Z
- **Rules or area:** `fn.contract.entries`, and every rule about an entry of `needs` or `gives`
- **Source:** the owner, in the thread "Document what needs and gives mean": "needs/gives are simply sugar over a longer input/output param list and they exist simply to make it ergonomic to not thread data in every call which is why the only requirement on them is fungibility. They should be identical otherwise in every other regard." On 2026-12-25 08:04Z the owner added that `f(a) needs(b)` is called as `f(a) # (b)` and not `f(a, b)`: "By 'sugar' what I meant is that the whole language should be consistent for both f(a, b) and f(a) needs (b) not that they are literally identical."
- **Serves:** P10
- **Recorded in:** [chapter 4](../../spec/04-functions.md), `AGENTS.md`; the rules that differ are in [contracts-differ-from-parameters](../../issues/contracts-differ-from-parameters.md)
- **Audit:** —

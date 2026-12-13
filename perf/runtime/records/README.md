# Recorded raw runs

Raw samples supporting reviewed local entries in `../log.jsonl` live here.
Keep their bytes unchanged: each history entry includes the artifact SHA-256.
The initial record measures the compiler at PR #62 using the first history
runner commit. Later tooling corrections do not retroactively change that run.
Automated observations and raw artifacts live on the `runtime-results` branch.

`kernels.json` and `kernels-repeat.json` are the two independent release
experiments behind [the matrix and sieve comparison](../KERNELS.md).
`kernels.csv` includes static instruction counts from the linked functions.

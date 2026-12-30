# Array initialization baseline

Run `run.py --proverb PATH --only scratch --only sparse --only build`
on Linux. Use `objdump -dr` on the matching objects under `build/`
(Rust uses a static archive). Check the relocations as well as the
instructions, since an unresolved call can hide a memset or memcpy.

All three kernels start at n and generate successive words with
`x = 33*x + 1`. They fold in increasing address order with
`sum = 31*sum + word`, starting at zero. Both operations wrap at 32 bits.
The oracle uses the closed form of the generator and a polynomial sum.
Reversing the fill changes the answer.

| Workload | Capacity | Words written | Timed inputs |
|---|---:|---|---|
| scratch | 1024 | all, forward | 1024 through 1021 |
| sparse | 4096 | first n, forward | 32 through 29 |
| build | 1024 | all, backward in a function returning the array by value | 1024 through 1021 |

C leaves storage unwritten in both variants. Rust starts with zeros in
idiomatic and uses MaybeUninit in optimized. Proverb starts with zeros
in both variants until the slot implementation is available. Every read
is within the written prefix. Inlining the builder is allowed.

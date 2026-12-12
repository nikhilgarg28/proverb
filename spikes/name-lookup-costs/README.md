# What name lookup costs

**Question.** What do glob imports, named imports, qualified paths and
trait-method dot calls cost in resolution, type checking and the core
checker, and what does an edit recompute?

**What was tried.** `gen.py` writes a package of 50 library modules with 40
public functions each, and 50 user modules whose 2,000 functions make
10,000 calls into them, in one of these styles: named imports, a glob of
every library, a facade module of glob re-exports with one glob of it, or
fully qualified paths. The method kinds put 50 traits of 40 methods on one
struct, called by dot (`trait`), by `Tr::m(&s)` (`traitq`), or as inherent
methods (`inherent`). `run.py` checks each cold, median of 5; `edit.py`
adds one public function to `lib0` and checks again warm.

```sh
python3 run.py <proverb> /tmp/nm 5 50 40 50 5 named glob facade qualified
python3 edit.py <proverb> /tmp/ne 50 40 50 5 named glob facade qualified
python3 run.py <proverb> /tmp/nm 3 10 5 200 5 trait inherent
```

Measured at `ba86377`, release build, a shared two-vCPU VM.

**Answer.**

| Style | Resolve | Type check | Warm rebuild after adding a function |
|---|---|---|---|
| qualified | 8.8 ms | 31 ms | 266 ms |
| named | 26 ms | 42 ms | 357 ms |
| glob | 112 ms | 32 ms | 514 ms |
| facade | 510 ms | 28 ms | 846 ms |

Every rebuild recomputed all 4,015 typed bodies whatever the style:
keys are program-wide today (RFC 0013, W2).

| Methods (2,000 on one type, 10,000 calls) | Type check | Core check |
|---|---|---|
| inherent | 61 ms | small |
| trait, dot call | 210 ms | 43.8 s |
| trait, `Tr::m(&s)` | 132 ms | about the same |

With 10 traits of 5 methods and 1,000 calling functions (5,000 calls), the
core check took 728 ms with trait methods and 22 ms with the same methods
inherent. It grows with the calling functions times the trait methods of
the type. Callgrind attributes most of it to `generics::prepare`, which
builds about a hundred member signatures for each function prepared, and
to the check memo hashing them.

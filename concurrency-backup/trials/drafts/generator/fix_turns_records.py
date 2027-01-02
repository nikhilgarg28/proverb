D='/home/user/proverb/design/decisions/'
T='''- **Source:** the owner, in the project thread "Design concurrency for Proverb"
- **Serves:** —
- **Recorded in:** RFC 0150 (proposed)
- **Audit:** —
'''
open(D+'select-takes-from-whoever-went-longest-ago.md','w').write('''# Of the sources that have something, `select` takes from the one that went longest ago, and there is no second `select` that goes by the order as written

- **Aliases:** —
- **Date (UTC):** 2026-12-26 07:34Z
- **Rules or area:** `select.turns`, `select.first` (proposed)
'''+T)
open(D+'a-fiber-lets-others-run-after-128-free-waits.md','w').write('''# A fiber whose waits never have to wait is made to let the others run, after 128 such waits in a row

- **Aliases:** —
- **Date (UTC):** 2026-12-26 07:34Z
- **Rules or area:** `fiber.yield` (proposed)
'''+T)
p=D+'select-is-a-function.md'
s=open(p).read().rstrip('\n')
assert 'Superseded' not in s
open(p,'w').write(s+"\n- **Superseded by:** [select-takes-from-whoever-went-longest-ago](select-takes-from-whoever-went-longest-ago.md) (which source wins; that `select` is a function of std and not a construct of the language stays)\n")
p='/home/user/proverb/issues/waiting-and-fibers.md'
s=open(p).read()
a="`fiber.spawn`, `fiber.group`, `fiber.pool`, `fiber.memory`, `fiber.local`, `cancel.report`, `select.first`, `drop.waits`"
assert s.count(a)==1
s=s.replace(a,"`fiber.spawn`, `fiber.yield`, `fiber.group`, `fiber.pool`, `fiber.memory`, `fiber.local`, `cancel.report`, `select.first`, `select.turns`, `drop.waits`")
s=s.rstrip('\n')+'''

### 2026-12-26, fairness

The owner asked whether `select` can keep a source waiting forever, and answered two more questions:

1. Of the sources that have something, `select` takes from the one that went longest ago. This replaces answer 10 above. The order as written decides only among those that have not gone yet.
   So there is no second `select` for a fixed order: a new `Turns` for each call gives that.
2. A fiber whose waits never have to wait lets the others run after 128 of them in a row, and a function lets a long computation do the same.

Settled while writing it down, and not asked:

3. The sources stand in one tuple, `turns.select((&mut a, &mut b))`. A function has a fixed number of parameters, so without the tuple there would be a `select` for each number of sources.
4. `yield_now` is in `std::task` and not in `std::fiber`, since a function that calls it may also run on a plain thread, and a target may have no `std::fiber`.
5. A scheduler that itself runs in a fiber lets the outer fibers run at the latest after 64 of its own turns, and any scheduler looks for finished I/O as often.
6. In a simulation the seed decides before each wait whether the others run first.
7. A waiting function that is written outside std counts only where it calls one of std's. One that mostly finds what it waits for before that calls `yield_now` now and then.
   A function that only counts, as Tokio has, can come later.
'''
open(p,'w').write(s)

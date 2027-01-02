Trial of moving the `Fungible` check from signatures to calls (2026-12-25, on main 46554f860). Not for merging.

- `compiler-trial.patch`: two switches, read from the environment. `PROVERB_TRIAL_ANY_NEEDS=1` lets any type stand in `needs`/`gives`; `PROVERB_TRIAL_CALL_RULE=1` refuses a call that leaves out an entry whose type is not known to be `Fungible` there. A call with any `#` list counts as fully written. `gives` has no such check.
- `std-unbounded.patch`: std's iterators and closure traits without the bound; `std-calls-that-would-write.txt` lists the lines refused then (202 calls on 195 lines).
- `map2.prvb` (through `needs`) and `params.prvb` (through parameters) exit 32; `scope5.prvb` 19; `bound.prvb` 4; `plain.prvb` 5. `forgot.prvb` and `number.prvb` must be refused. `map.prvb` is the form we want and stops at P0300, because `#` takes only locals.

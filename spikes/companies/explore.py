"""A finite scheduling check independent of the unbounded path proof in Locks.lean."""
from collections import deque

IDS = range(2)
NONE = -1


def put(pair, index, value):
    out = list(pair)
    out[index] = value
    return tuple(out)


def schedules(ranks, allowed, hide_held=False):
    empty = (NONE, NONE)
    queue = deque([((empty, empty), ())])
    seen = set()
    witness = {}
    while queue:
        (owner, waiting), trace = queue.popleft()
        if (owner, waiting) in seen:
            continue
        seen.add((owner, waiting))
        for task in IDS:
            target = waiting[task]
            if target != NONE:
                other = owner[target]
                if other == task:
                    witness.setdefault("self", trace)
                elif other != NONE and waiting[other] != NONE and owner[waiting[other]] == task:
                    witness.setdefault("pair", trace)
                elif other == NONE:
                    queue.append(((put(owner, target, task), put(waiting, task, NONE)),
                                  trace + (f"T{task} gets L{target}",)))
                continue
            held = [] if hide_held else [k for k in IDS if owner[k] == task]
            for lock in IDS:
                if owner[lock] == task:
                    queue.append(((put(owner, lock, NONE), waiting),
                                  trace + (f"T{task} releases L{lock}",)))
                if all(allowed(ranks[k], ranks[lock]) for k in held):
                    queue.append(((owner, put(waiting, task, lock)),
                                  trace + (f"T{task} requests L{lock}",)))
    return len(seen), witness


def explore():
    strict = lambda x, y: x < y
    for label, ranks, test, hidden, expected in (
        ("ordered", (10, 20), strict, False, False),
        ("equal ranks, strict", (7, 7), strict, False, False),
        ("equal ranks, relaxed", (7, 7), lambda x, y: x <= y, False, True),
        ("hidden holdings", (10, 20), strict, True, True),
    ):
        states, cycles = schedules(ranks, test, hidden)
        if set(cycles) != ({"self", "pair"} if expected else set()):
            raise RuntimeError(f"Unexpected schedule result for {label}")
        print(f"{label} -> {states} states, cycles {sorted(cycles)}")
        if "pair" in cycles:
            print("  " + ", ".join(cycles["pair"]))


if __name__ == "__main__":
    explore()

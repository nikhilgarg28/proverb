"""Exercise the same bounded span search in two distinct parsers."""
from study import DIR, HERE, source
import json_match


def programs():
    find = (DIR / "find.prvb").read_text()
    span = (DIR / "span.prvb").read_text()
    word = (HERE / "word.prvb").read_text()
    rows = source("csv", "span")
    start = rows.index("            while i < end {")
    stop = rows.index("            out = transfer", start)
    yield "rows", rows, word + find + rows[:start] + """            i = find(&x, i, end, 44, 10, 34);
""" + rows[stop:]
    tape = json_match.sources()["proverb"]
    start = tape.index("        if copy8(")
    stop = tape.index("            let c =", start)
    # The lexer has already validated raw UTF-8. Only backslashes require conversion.
    changed = tape[:start] + """        let mut next = p as usize;
        let upper = stop as usize;
        let mut valid: @(next <= upper) = _;
        if p + 8 <= stop {
            next = find(&x, p as usize, upper, 92, 92, 92);
            valid = _;
        }
        if next > (p as usize) {
            let len = next - (p as usize);
            if (out as usize) + len > (limit as usize) { return 4294967295; }
            out = u32::truncate(transfer(&x, &mut y, p as usize, out as usize, len));
            p = u32::truncate(next);
        } else {
""" + tape[stop:]
    yield "tape", tape, span + changed.replace("fn plain(", find + "\nfn plain(")


def run(root, driver, cache, rounds, builds, seed):
    import csv
    import ctypes as ct
    import random
    import time
    from bench import CAP, load
    from study import fixtures

    rng = random.Random(seed)
    if driver:
        with (root / "search-compile.csv").open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow("app variant round elab_ms erase_ms lower_ms pack_ms verify_ms opt_ms object_ms size".split())
            for name, old, new in programs():
                for r in range(builds):
                    for key, text in rng.sample([("old", old), ("new", new)], 2):
                        path = root / f"{name}.prvb"
                        path.write_text(text)
                        costs = json_match.compile_pv(root, driver, root / "probe", name+key, path)
                        writer.writerow([name, key, r, *costs])
                        json_match.command("cc", "-shared", root / f"{name}{key}.o", "-o", root / f"{name}{key}.so")
    peers = {k: load(root / f"tape{k}.so") for k in ("old", "new")}
    buf = json_match.Buffers()
    json_match.check(peers, buf, 100)
    with (root / f"tape-{seed}.csv").open("w") as f:
        json_match.measure(peers, buf, json_match.fixtures(cache), rounds, f)
    peers = {k: load(root / f"rows{k}.so") for k in ("old", "new")}
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    with (root / f"rows-{seed}.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("file peer round bytes calls elapsed_ns".split())
        cases = [(name, data, expected) for name, data, expected in fixtures(seed) if name == "csv"]
        for width in (4, 16, 256):
            data = (b"x"*width + b",abc\n") * (800000 // (width+5))
            cases.append((str(width), data, data))
        for name, data, want in cases:
            x[:len(data)] = data
            args = x, y, len(data), CAP, 0
            for r in range(rounds):
                for key in rng.sample(list(peers), 2):
                    fn = peers[key]
                    ct.memset(y, 165, CAP)
                    start = time.thread_time_ns()
                    for _ in range(8):
                        assert fn(*args) == len(want)
                    ns = time.thread_time_ns()-start
                    assert y[:len(want)] == want
                    writer.writerow([name, key, r, len(data), 8, ns])


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cache", required=True, type=Path)
    parser.add_argument("--driver", type=Path)
    parser.add_argument("--builds", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--seed", type=int, default=328)
    args = parser.parse_args()
    run(args.out.resolve(), args.driver, args.cache, args.rounds, args.builds, args.seed)

"""Isolate scoped unsigned facts on matched sources and five source variants."""
import argparse
import csv
import ctypes as ct
import json
import os
from pathlib import Path
import random

import bench
import bounds
import json_match as matched
from bench import HERE, command

GROUPS = {"map": ["map", "probe_map"], "deflate": ["deflate", "prefix", "mismatch"],
          "inflate": ["inflate"], "json": ["json", "quoted", "wide"]}


def sources(root):
    base = dict(bench.sources())
    for task in ("map", "inflate"):
        (root / f"{bounds.CASES[task]}.prvb").write_text(base[task])
    command("patch", "-p0", "--batch", "--fuzz=0", "-i", HERE / "bounds.patch", cwd=root)
    for task in ("map", "inflate"):
        base[task] = (root / f"{bounds.CASES[task]}.prvb").read_text()
    base["json"] = matched.sources()["proverb"]
    for task, cases in GROUPS.items():
        for name in cases:
            (root / f"{name}.prvb").write_text(base[task])
    command("patch", "-p0", "--batch", "--fuzz=0", "-i", HERE / "orders.patch", cwd=root)


def strip_orders(p):
    count = 0
    for f in p["functions"]:
        for i, stmt in enumerate(f["statements"]):
            if "Order" in stmt:
                # Preserve arena indices and every other annotation.
                count += 1
                f["statements"][i] = {"Block": []}
    return count


def prepare(root, driver):
    groups = {}
    for task, cases in GROUPS.items():
        groups[task] = cases.copy()
        for name in cases:
            core = root / f"{name}.core"
            core.write_text(command(driver, "elab", core.with_suffix(".prvb"), "--core"))
            p = json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=bench.integers)
            core.with_suffix(".json").write_text(json.dumps(p))
            count = strip_orders(p)
            print(name, count, flush=True)
            if count:
                (root / f"{name}_off.json").write_text(json.dumps(p))
                groups[task].append(name + "_off")
    return groups


def build(root, groups, rounds):
    probe = bench.adapter(root / "probe", harness=HERE / "adapter.rs")
    rng = random.Random(1723)
    cases = sum(groups.values(), [])
    with (root / "compile.csv").open("w") as output:
        log = csv.writer(output, lineterminator="\n")
        log.writerow(["round", "case", "lower", "pack", "verify", "opt", "emit", "bytes"])
        for r in range(rounds):
            for name in rng.sample(cases, len(cases)):
                obj = root / f"{name}.o"
                times = command(probe, root / f"{name}.json", obj, "native", "timings").split()
                assert len(times) == 5
                log.writerow([r, name, *times, obj.stat().st_size])
    bins = {}
    for name in cases:
        obj = root / f"{name}.o"
        command("gcc", "-shared", obj, "-o", obj.with_suffix(".so"))
        bins[name] = bench.load(obj.with_suffix(".so"))
        if name.endswith("_off"):
            print(name, "identical", obj.read_bytes() == (root / f"{name[:-4]}.o").read_bytes())
    return bins


def lookup(root, driver):
    # Exercise the adapter only on inputs satisfying the entry contract.
    core = root / "lookup.core"
    core.with_suffix(".prvb").write_text("""fn process(x: &[u8; 2097152], _y: &mut [u8; 2097152], index: u32, count: u32, _mode: u32) -> u32
    needs(@(index < count), @(count <= 2097152))
{
    if index >= 2097152 { return 4294967295; }
    x[index as usize] as u32
}
""")
    core.write_text(command(driver, "elab", core.with_suffix(".prvb"), "--core"))
    p = json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=bench.integers)
    x, y = ct.create_string_buffer(bench.CAP), ct.create_string_buffer(bench.CAP)
    for name in ("lookup", "lookup_off"):
        ir = root / f"{name}.json"
        ir.write_text(json.dumps(p))
        obj = ir.with_suffix(".o")
        command(root / "probe/adapter", ir, obj, "native", "timings")
        command("gcc", "-shared", obj, "-o", obj.with_suffix(".so"))
        fn = bench.load(obj.with_suffix(".so"))
        rng = random.Random(123)
        for n in [1, bench.CAP] + [rng.randint(1, bench.CAP) for _ in range(10000)]:
            for i in (0, n - 1, rng.randrange(n)):
                want = rng.randrange(256)
                x[i] = want
                assert fn(x, y, i, n, 0) == want
        if name == "lookup":
            assert strip_orders(p) == 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("driver", "cache", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--compile-rounds", type=int, default=5)
    parser.add_argument("--trials", type=int, default=250)
    args = parser.parse_args()
    if not __debug__ or min(args.rounds, args.compile_rounds, args.trials) < 1:
        parser.error("enable assertions and use positive counts")
    os.environ["RUST_MIN_STACK"] = "33554432"
    root = args.out.resolve()
    root.mkdir(parents=True)
    sources(root)
    groups = prepare(root, args.driver.resolve())
    bins = build(root, groups, args.compile_rounds)
    lookup(root, args.driver.resolve())
    files, _, maps = bench.corpus(args.cache)
    docs = matched.fixtures(args.cache)
    jsons = {n: bins[n] for n in groups.pop("json")}
    buf = matched.Buffers()
    matched.check(jsons, buf, 2 * args.trials)
    for n in groups["deflate"]:
        bounds.identical({"base": (bins["deflate"], 0), "proverb": (bins[n], 0)}, files)
    bench.differential({"deflate": {"proverb": (bins["mismatch"], 0)},
                        "inflate": {"proverb": (bins["inflate"], 0)}}, args.trials)
    peers = {k: {n: (bins[n], 0) for n in ns} for k, ns in groups.items()}
    os.sched_setaffinity(0, {args.cpu})
    for run in (1, 2):
        with (root / f"stream{run}.csv").open("w") as out:
            bench.measure(peers, files, docs, maps, args.rounds, out)
        with (root / f"json{run}.csv").open("w") as out:
            matched.measure(jsons, buf, docs, args.rounds, out)
        files, docs, maps = [dict(reversed(list(x.items()))) for x in (files, docs, maps)]


if __name__ == "__main__":
    main()

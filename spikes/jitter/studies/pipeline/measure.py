"""Run python3 measure.py /absolute/path/to/proverb > runs.jsonl from Linux x86_64.
Use a release build of the driver. Proverb uses the dev profile. Stdout is raw data.
"""

from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys, time, os, re
from collections import defaultdict

cli = str(Path(sys.argv[1]).resolve())
reps = int(os.getenv("REPS", "7"))
sizes = [int(s) for s in os.getenv("SIZES", "100 1000 5000").split()]


def measure(root, n, case, args, i):
    cmd = [
        cli,
        args[0],
        "-j" if args[0] == "test" else "--threads",
        "4",
        "--timings",
        *args[1:],
    ]
    start = time.perf_counter()
    r = subprocess.run(cmd, cwd=root, capture_output=True, text=True, timeout=900)
    wall = (time.perf_counter() - start) * 1000
    if r.returncode or (
        "probe0" in args
        and not re.search(r"test probe0 \.\.\. ok|probe0: test", r.stdout)
    ):
        raise RuntimeError((cmd, r.returncode, r.stderr[:3000], r.stdout[:300]))
    stages, counts = defaultdict(float), defaultdict(list)
    for line in r.stderr.splitlines():
        m = re.fullmatch(r"\s+(\S+)\s+([\d.]+) ms", line)
        if m:
            stages[m[1]] += float(m[2])
        m = re.fullmatch(r"\s+(\S+)\s+(\d+) reused, (\d+) recomputed", line)
        if m:
            counts[m[1]].append([int(m[2]), int(m[3])])
    assert "total" in stages, r.stderr
    print(
        json.dumps(
            dict(
                n=n,
                case=case,
                i=i,
                wall_ms=wall,
                args=cmd[1:],
                stages=stages,
                counts=counts,
                log=r.stderr,
            )
        ),
        flush=True,
    )


def bench(n, root, chapter):
    (root / "Proverb.toml").write_text('[package]\nname = "bench"\n')
    src = root / "src"
    src.mkdir()
    lib = "".join(f"pub mod m{i};\n" for i in range(10))
    if not chapter:
        lib += "".join(
            f"#[test] fn probe{i}() {{ assert(m{i % 10}::leaf{i // 10}() > 0u32); }}\n"
            for i in range(100)
        )
    (src / "lib.prvb").write_text(lib)

    def edit(m, value):
        path = src / f"m{m}.prvb"
        path.write_text(
            "".join(
                f"pub fn leaf{j}() -> u32 {{ {value if j == 0 else j + 1}u32 }}\n"
                for j in range(n // 10)
            )
        )

    for m in range(10):
        edit(m, 10000)
    focus = ["test", "probe0", "--", "--exact"]
    check = ["check", "--chapter13"]
    build = ["build", "--chapter13", "--emit", "obj"]
    if chapter:
        measure(root, n, "13 initial check", check, -1)
        for i in range(reps):
            edit(0, 11000 + i)
            measure(root, n, "13 edit check", check, i)
            measure(root, n, "13 unchanged check", check, i)
            edit(0, 12000 + i)
            measure(root, n, "13 edit object", build, i)
        return
    measure(root, n, "initial", focus, -1)
    for i in range(reps):
        measure(root, n, "unchanged", focus, i)
        edit(0, 11000 + i)
        measure(root, n, "selected edit", focus, i)
        edit(1, 12000 + i)
        measure(root, n, "unselected edit", focus, i)
        edit(0, 13000 + i)
        measure(root, n, "edit list", focus + ["--list"], i)
        edit(0, 14000 + i)
        measure(root, n, "edit suite", ["test"], i)
        measure(root, n, "focus after suite", focus, i)


if __name__ == "__main__":
    for n in sizes:
        for chapter in [False, True]:
            with TemporaryDirectory() as root:
                bench(n, Path(root), chapter)

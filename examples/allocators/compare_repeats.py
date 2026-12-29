"""Measure the cost of stating a repeated array proof four ways on Linux."""

import argparse
from pathlib import Path
import resource
from statistics import median
import subprocess
import tempfile

# No program loops. Increase only the numeral in the repeat and its proof.
TEMPLATE = """use std::logical::{Model, congr, length, read_at, repeated_at, snapshots};

fn first(v: u8, _other: u8) {
    let a = [v; COUNT];
    let s = &a[..];
    let xs = snapshots(snap!(s));
    let x = snap!(v);
    let _all: @(forall |j: Nat| CLAIM) = |j, b| {
        let same: @(read_at(xs, j, BOUND) === x) = repeated_at(COUNT, x, j)(b);
        RESULT
    };
}
"""


def program(view, count, correct):
    code = TEMPLATE.replace("BOUND", "_" if view == "index" else "b")
    if view == "exact":
        code = code.replace("Model, congr, ", "")
        claim = "j < length(xs) ==> read_at(xs, j, _) === " + ("x" if correct else "snap!(_other)")
        result = "same"
    else:
        if view == "model":
            claim = "j < length(xs) ==> u8::model(read_at(xs, j, _)) === "
        elif view == "named":
            code = code.replace(
                "    let x = snap!(v);",
                "    let x = snap!(v);\n    let _len: @(length(xs) === COUNT) = _;",
            )
            claim = "j < length(xs) ==> s[j] === "
        else:
            code = code.replace("length, ", "")
            claim = "j < COUNT ==> s[j] === "
        claim += "v" if correct else "_other"
        result = "congr(same, |byte: Snap<u8>| u8::model(byte))"
    return code.replace("CLAIM", claim).replace("RESULT", result).replace("COUNT", str(count))


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def measure(driver, path, view, n, correct):
    path.write_text(program(view, n, correct))
    start = child_cpu()
    run = subprocess.run(
        [driver, "check", path, "--threads", "1", "--deny-warnings"],
        capture_output=True, text=True, timeout=90,
    )
    ms = 1000 * (child_cpu() - start)
    expected = run.returncode == 0 if correct else (
        run.returncode == 1 and "error[P0200]" in run.stderr
    )
    if not expected:
        raise RuntimeError(f"{view} {n} correct={correct}\n{run.stdout}{run.stderr}")
    return ms


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--driver", default="proverb")
    cli.add_argument("--samples", type=int, default=3)
    args = cli.parse_args()
    if args.samples < 1:
        cli.error("--samples must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "repeat_case.prvb"
        print("view elements valid_ms wrong_value_ms", flush=True)
        for view in ("exact", "model", "named", "index"):
            sizes = (64, 32768) if view == "index" else (64, 32768, 262144)
            rows = {(n, ok): [] for n in sizes for ok in (True, False)}
            for trial in range(args.samples + 1):
                for n, ok in rows:
                    value = measure(args.driver, path, view, n, ok)
                    if trial:
                        rows[n, ok].append(value)
            for n in sizes:
                times = [median(rows[n, ok]) for ok in (True, False)]
                print(view, n, *(round(t, 1) for t in times), flush=True)


if __name__ == "__main__":
    main()

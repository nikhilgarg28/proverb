"""Measure the cost of promising an empty suffix while filling Copy slots."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import tempfile

from compare import FLAGS, HERE, check


def variants(length, finish):
    # Use exactly the same payload, cursor arithmetic and final read in
    # all three cases. Assignment is legal here because u32 is Copy.
    source = (HERE / "prefix-loop.prvb").read_text()
    if not finish:
        source = source.split("    let ys = finish<")[0] + "    0\n}\n"
        source = source.replace("{Slot, finish}", "Slot")
    for text in ("4usize", "; 4]", "j < 4"):
        assert text in source
        source = source.replace(text, text.replace("4", str(length)))
    assign = source.replace("data[i].write(i as u32);", "data[i] = Slot::Full(i as u32);")
    prefix = "".join(line for line in assign.splitlines(keepends=True)
                     if "let mut empty:" not in line and "empty = _;" not in line)
    assert source != assign and len(assign.splitlines()) == len(prefix.splitlines()) + 2
    return {"write": source, "assign": assign, "prefix": prefix}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=2, help="Each round rotates all three cases")
    args = parser.parse_args()
    if args.rounds < 1 or args.output.exists():
        parser.error("Choose at least one round and a new output file")
    driver = args.compiler.resolve()
    report = {"compiler": hashlib.sha256(driver.read_bytes()).hexdigest(),
              "flags": FLAGS, "cases": []}
    check(driver, "control.prvb")
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "suffix.prvb"
        for length, finish in [(4, True), (1024, False)]:
            programs = variants(length, finish)
            cases = {k: {"mode": k, "length": length, "finish": finish,
                         "source": hashlib.sha256(s.encode()).hexdigest(), "samples": []}
                     for k, s in programs.items()}
            keys = list(cases)
            for _ in range(args.rounds):
                for i in range(len(keys)):
                    for name in keys[i:] + keys[:i]:
                        source.write_text(programs[name])
                        cases[name]["samples"].append(check(driver, source))
                keys.reverse()
            report["cases"].extend(cases.values())
            for case in cases.values():
                stage = statistics.median(s["stages_ms"]["chapter13-check"] for s in case["samples"])
                print(f"{case['mode']}, capacity {length}, median {stage:.1f} ms in Chapter 13",
                      flush=True)
    with args.output.open("x") as out:
        json.dump(report, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()

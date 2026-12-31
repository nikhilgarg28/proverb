#!/usr/bin/env python3
"""Write `snap!(..)` where RFC 0218 asks for it.

Runs `proverb check` with the given arguments, wraps each place that is
reported as a model where a snapshot is expected, and repeats until none is
left. Run it from the repository root, for example:

    tools/add-snap.py <proverb> --std std <file.prvb>
"""
import re
import subprocess
import sys

MESSAGE = "a name here is the model, and this takes a snapshot"


def reported(command):
    out = subprocess.run(command, capture_output=True, text=True).stderr
    found = set()
    for block in re.split(r"\n(?=error|warning)", out):
        if MESSAGE not in block:
            continue
        at = re.search(r"--> (.+):(\d+):(\d+)", block)
        carets = re.search(r"\| *(\^+) read as its model", block)
        if at and carets:
            found.add((at[1], int(at[2]), int(at[3]), len(carets[1])))
    return found, out


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    command = [sys.argv[1], "check", *sys.argv[2:]]
    total = 0
    while True:
        found, out = reported(command)
        if not found:
            break
        files = {}
        for path, line, column, length in found:
            files.setdefault(path, []).append((line, column, length))
        for path, places in files.items():
            with open(path, encoding="utf-8") as source:
                lines = source.read().split("\n")
            # from the end, so that earlier columns stay where they are
            for line, column, length in sorted(places, reverse=True):
                text = lines[line - 1]
                start, end = column - 1, column - 1 + length
                lines[line - 1] = f"{text[:start]}snap!({text[start:end]}){text[end:]}"
            with open(path, "w", encoding="utf-8") as source:
                source.write("\n".join(lines))
        total += len(found)
        print(f"wrapped {len(found)} places in {len(files)} files", flush=True)
    print(f"{total} places in all")
    if "error" in out:
        print(out[:4000])
        sys.exit(1)


if __name__ == "__main__":
    main()

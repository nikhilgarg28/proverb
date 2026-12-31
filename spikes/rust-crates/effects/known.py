"""Compares what rust-effects found in `known` (standard input) with its marks."""
import pathlib, re, sys
found = {}
for line in sys.stdin:
    name, *whats = line.rstrip("\n").split("\t")
    found[name] = {"?" if w[0] == "?" else w.split(" [")[0] for w in whats if w}
source = pathlib.Path(__file__).with_name("known").joinpath("rust/shim/src/lib.rs").read_text()
bad = 0
marks = re.findall(r"//([=+]) ?(.*)\npub fn (\w+)", source)
for mark, want, name in marks:
    want, got = set(want.split()), found.get(name)
    ok = got is not None and (got == want if mark == "=" else want <= got)
    bad += not ok
    print("ok   " if ok else "WRONG", name, "wants", *want, "got", *sorted(got or ["no answer"]))
print(len(marks), "functions,", bad, "wrong")
sys.exit(bad > 0)

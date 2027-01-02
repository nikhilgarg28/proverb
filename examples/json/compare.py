"""Generate client tests using Python's json and an optional JSONTestSuite checkout."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE.parents[1] / "compiler/target/release/proverb"


def array(data):
    return "[" + ", ".join(map(str, data)) + "]"


def fixture(data):
    # Keep the two large rejection cases byte-exact without generating
    # hundreds of thousands of integer literals for the compiler.
    if data == b"[" * 100000:
        return "let doc = [91u8; 100000];"
    if data == b'[{"":' * 50000 + b"\n":
        return """
    let mut doc = [10u8; 250001];
    let pattern = [91u8, 123, 34, 34, 58];
    let mut i = 0usize;
    while i < 250000 {
        doc[i] = pattern[i % 5];
        i += 1;
    }
"""
    return f"let doc: [u8; {len(data)}] = {array(data)};"


def suite(root):
    folder = root / "test_parsing"
    files = sorted(folder.glob("[yn]_*.json"))
    if not files:
        raise ValueError(f"no JSONTestSuite y_ or n_ files in {folder}")
    for i, path in enumerate(files):
        name = re.sub(r"[^a-zA-Z0-9_]", "_", path.stem)
        expected = "true" if name.startswith("y_") else "false"
        yield f"""
#[test]
fn case_{i}_{name}() needs(Abort) {{
    {fixture(path.read_bytes())}
    assert(json::valid(&doc[..]) == {expected});
}}
"""


def projections():
    keys = ["", 'a"b', "x\ty", "café", "𝄞"]
    values = [None, False, -32, 1.25, "a b\\c", [], {}, [1, {"k": True}]]
    for i, value in enumerate(values):
        for ascii_only in (False, True):
            key = keys[i % len(keys)]
            doc = json.dumps({"before": {key: 0}, key: value, "after": []},
                             ensure_ascii=ascii_only, indent=2).encode()
            yield projection(f"{i}_{int(ascii_only)}", key, doc, ascii_only)

    # Include the singleton path, a number wider than a machine word,
    # and nearby cases which must go through the general reader.
    for i, (key, value) in enumerate([
        ("", 0), ("a", 1), ("count", 300), ("z" * 33, 10**40 + 7),
        ("Mixed", 8), ("id", -9), ("id", 0.75), ("id", "12"),
    ]):
        doc = json.dumps({key: value}, separators=(",", ":")).encode()
        yield projection(f"single_{i}", key, doc, True)


def projection(label, key, doc, ascii_only):
    selected = json.loads(doc)[key]
    expected = json.dumps(selected, ensure_ascii=ascii_only, separators=(",", ":")).encode()
    n = len(expected)
    return f"""
#[test]
fn projection_{label}() needs(Abort) {{
    {fixture(doc)}
    let key: [u8; {len(key.encode())}] = {array(key.encode())};
    let expected: [u8; {n}] = {array(expected)};
    let mut out = [0u8; {n}];
    let result = json::project(&doc[..], &key[..], &mut out[..]);
    assert(match result {{ Some(n) => n == {n}, None => false }});
    let mut i = 0usize;
    while i < {n} {{
        assert(out[i] == expected[i]);
        i += 1;
    }}
}}
"""


def benchmark(seed):
    row = [seed % 10, {"name": "a b", "ok": True}, -12.5]
    result = 0
    for byte in json.dumps(row, separators=(",", ":")).encode():
        result = (result * 31 + byte) % (1 << 32)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", nargs="?", type=Path, help="root of nst/JSONTestSuite")
    args = parser.parse_args()
    case = json.loads((HERE / "bench.json").read_text())
    if case["expected"] != [benchmark(case["input"] - i) for i in range(4)]:
        raise ValueError("benchmark expectations differ from Python")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        shutil.copy(HERE / "Proverb.toml", root)
        shutil.copytree(HERE / "src", root / "src")
        (root / "tests").mkdir()
        tests = list(projections())
        if args.suite:
            tests.extend(suite(args.suite))
        (root / "tests/reference.prvb").write_text("".join(tests))
        subprocess.run(
            [DRIVER, "test", "--manifest-path", root / "Proverb.toml",
             "--test", "reference", "--", "--require-match"],
            check=True,
        )


if __name__ == "__main__":
    main()

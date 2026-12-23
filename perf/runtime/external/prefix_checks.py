"""Check the pre-optimization LLVM read extent of full and partial scans."""
import argparse
import json
from pathlib import Path
import tempfile

import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    args = parser.parse_args()
    source = (run.HERE / "framing.prvb").read_text()
    shorter = source.replace("4097", "193").replace("&[u32; 193]", "&[u32; 4097]")
    tests = [
        ("full", source, 4097 * 4),
        ("prefix", shorter, 193 * 4),
        ("fixed", shorter.replace("x[i]", "x[4]"), 0),
        ("partial", shorter.replace("i < 193", "i < 192", 1), 0),
        ("shared-counter", shorter.replace("x[i] >> 16", "(x[i] ^ x[i]) >> 16"), 193 * 4),
    ]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        compiler = run.adapter(root / "probe")
        for label, text, expected in tests:
            src = root / "scan.prvb"
            src.write_text(text)
            core = root / "core.json"
            core.write_text(run.command(args.driver, "elab", src, "--core"))
            ir = root / "ir.json"
            raw = run.command(args.driver, "erase", "--plan", "facts", core)
            ir.write_text(json.dumps(json.loads(raw, object_hook=run.integers)))
            run.command(compiler, ir, root / "scan.o", "32", "1", "native", "4097",
                        f"prefix-{expected}")
            print(f"{label} passed ({expected} bytes)")


if __name__ == "__main__":
    main()

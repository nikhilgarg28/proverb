"""Count plans and compare analysis with a same-image cache hit, before target selection."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

from compare import HERE, SUITE

sys.path.insert(0, str(SUITE / "external"))
from portable import HOLDOUTS
from pipeline import CASES as PIPELINE
from run import CASES, command, compile_probe, integers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    args = parser.parse_args()
    sources = {p.parent.name: p for p in SUITE.glob("*/idiomatic.prvb")}
    sources.update({p.stem: p for p in (SUITE / "broad").glob("*.prvb")})
    sources.update({f"external-{case}": SUITE / "external" / f"{case}.prvb" for case in (*CASES, *HOLDOUTS, *PIPELINE)})
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        probe = compile_probe(HERE / "plans.rs", root / "probe")
        print("case,functions,planned,fills,dot,sad,byte_product,threshold,window,diffusion,scalar_candidates,scalar_selected,tables,ranks,fresh_ns,reused_ns")
        for name, source in sorted(sources.items()):
            core, ir = root / "core.json", root / "ir.json"
            core.write_text(command(args.driver, "elab", source, "--core"))
            program = json.loads(command(args.driver, "erase", core), object_hook=integers)
            ir.write_text(json.dumps(program))
            print(name, command(probe, ir, "private" if name.startswith("external-") else "public").strip(),
                  sep=",", flush=True)


if __name__ == "__main__":
    main()

"""Count plans and compare analysis with a same-image cache hit, before target selection."""
import argparse
import json
import os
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
    parser.add_argument("--streams", action="store_true", help="inspect the four whole-buffer programs")
    args = parser.parse_args()
    sources = {p.parent.name: p for p in SUITE.glob("*/idiomatic.prvb")}
    sources.update({p.stem: p for p in (SUITE / "broad").glob("*.prvb")})
    sources.update({f"external-{case}": SUITE / "external" / f"{case}.prvb" for case in (*CASES, *HOLDOUTS, *PIPELINE)})
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args.streams:
            sys.path.insert(0, str(SUITE / "streams"))
            from bench import sources as stream_sources
            sources = {}
            for name, text in stream_sources():
                if not name.endswith("_scalar"):
                    source = root / f"{name}.prvb"
                    source.write_text(text)
                    sources[name] = source
        probe = compile_probe(HERE / "plans.rs", root / "probe")
        print("case,functions,planned,fills,dot,sad,byte_product,threshold,window,diffusion,scalar_candidates,scalar_selected,tables,ranks,without_repeat,byte_maps,dense,fresh_ns,reused_ns")
        for name, source in sorted(sources.items()):
            core, ir = root / "core.json", root / "ir.json"
            core.write_text(command(args.driver, "elab", source, "--core",
                                    env=dict(os.environ, RUST_MIN_STACK="16777216")))
            program = json.loads(command(args.driver, "erase", "--plan", "facts", core), object_hook=integers)
            ir.write_text(json.dumps(program))
            print(name, command(probe, ir, "private" if args.streams or name.startswith("external-") else "public").strip(),
                  sep=",", flush=True)


if __name__ == "__main__":
    main()

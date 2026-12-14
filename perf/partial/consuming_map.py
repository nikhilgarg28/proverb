"""Run the owning array map and reject a second take at the same index."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--backend", choices=["llvm", "cranelift", "c"])
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    source = Path(__file__).with_name("consuming-map.prvb")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "map"
        for backend in ([args.backend] if args.backend else ["llvm", "cranelift", "c"]):
            subprocess.run([compiler, "build", source, "--chapter13", "--profile",
                            "release", "--backend", backend, "--timings", "-o", exe],
                           check=True)
            code = subprocess.run([exe]).returncode
            if code != 12:
                raise SystemExit(f"{backend} produced {code}, expected 12")
        bad = Path(tmp) / "twice.prvb"
        take = "let v = slots[b.len].take();"
        program = source.read_text()
        if program.count(take) != 1:
            raise SystemExit("could not locate the consuming read")
        bad.write_text(program.replace(take, take + """
        let extra = slots[b.len].take();
        slots[b.len].write(extra);"""))
        result = subprocess.run([compiler, "check", bad, "--chapter13"],
                                capture_output=True, text=True)
        if (not result.returncode or "P0312" not in result.stderr
                or "let extra" not in result.stderr):
            raise SystemExit(f"expected rejection at the second take\n{result.stderr}")
        print("rejected the second take")


if __name__ == "__main__":
    main()

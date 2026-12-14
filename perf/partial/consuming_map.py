"""Check an owning array map with a function pointer or a proved step."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--backend", choices=["llvm", "cranelift", "c"])
    parser.add_argument("--contract", action="store_true",
                        help="run std::partial::map and check the step contract")
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    source = Path(__file__).with_name("checked-map.prvb" if args.contract else "consuming-map.prvb")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "map"
        for backend in ([args.backend] if args.backend else ["llvm", "cranelift", "c"]):
            subprocess.run([compiler, "build", source, "--chapter13", "--profile",
                            "release", "--backend", backend, "--timings", "-o", exe],
                           check=True)
            code = subprocess.run([exe]).returncode
            if code != 12:
                raise SystemExit(f"{backend} produced {code}, expected 12")
        program = source.read_text()
        if args.contract:
            bad = Path(tmp) / "invalid.prvb"
            for name, before, after, diagnostic in [
                ("step contract", "{ t.x }", "{ 0u32 }", "P0200"),
                ("step implementation", "let value = x.x;", "let value = 0u32;", "P0312"),
                ("returned index", "r[0] === 1u32", "r[1] === 1u32", "P0312"),
            ]:
                if program.count(before) != 1:
                    raise SystemExit(f"could not locate {name}")
                bad.write_text(program.replace(before, after))
                result = subprocess.run([compiler, "check", bad, "--chapter13"],
                                        capture_output=True, text=True)
                if not result.returncode or diagnostic not in result.stderr:
                    raise SystemExit(f"expected {diagnostic} for {name}\n{result.stderr}")
                print(f"rejected incorrect {name} with {diagnostic}")
            return
        bad = Path(tmp) / "twice.prvb"
        take = "let v = slots[b.len].take();"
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

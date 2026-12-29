"""Check the generated fixture and distinguish proof failures from client failures."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from derive import HERE, generate


def check_grammar():
    for fields in ("pub pointer: Ptr<u8>", "hidden: u16", "pub x: u8, pub x: bool",
                   "pub items: Vec<u32, Malloc>", "pub next: Chain", ""):
        try:
            generate("#[derive(Copy)] pub struct Chain {" + fields + "}", "model")
        except ValueError:
            continue
        raise ValueError(f"accepted unsupported fields {fields!r}")


def check_mutations(driver):
    with tempfile.TemporaryDirectory() as work:
        root = Path(work) / "rkyv"
        shutil.copytree(HERE, root, ignore=shutil.ignore_patterns("target", "__pycache__"))
        file = root / "tests/schema/archived.prvb"
        baseline = file.read_text()
        cmd = [driver, "test", "--manifest-path", root / "Proverb.toml",
               "--test", "derived", "--", "--require-match"]
        subprocess.run(cmd, check=True)
        cases = [
            ("serial: self.serial,", "serial: self.serial.wrapping_add(1),",
             "error[P0312]", "Self::restore(snap!(wire))"),
            ("let _field0 = self.id.get();", "let _field0 = self.id.get().wrapping_add(1);",
             "error[P0312]", "out.id === self.id"),
            ("if self.id != view.id.get()", "if false",
             "error[P0312]", "r.id === self.id"),
            ("let _ = writer.value(&self.id)?;",
             "let wrong = 0u64; let _ = writer.value(&wrong)?;",
             "test owned_round_trip ... FAILED", "test nested_codec ... ok"),
        ]
        for old, new, expected, site in cases:
            if baseline.count(old) != 1:
                raise ValueError(f"expected one mutation site for {old!r}")
            file.write_text(baseline.replace(old, new))
            result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode == 0 or expected not in result.stdout or site not in result.stdout:
                raise ValueError(f"unexpected result after {new!r}\n{result.stdout}")
            print(f"{old} → {expected}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    check_grammar()
    subprocess.run([sys.executable, HERE / "derive.py", "--proverb", args.proverb, "--check"],
                   check=True)
    print("Grammar checks passed and generated source is current", flush=True)
    if args.mutations:
        check_mutations(args.proverb)

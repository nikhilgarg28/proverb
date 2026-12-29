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


    for invalid in (
        "#[derive(Copy)] pub enum Bad { Miss, Miss }",
        "#[derive(Copy)] pub enum Bad { None, Some(Text) }",
        "#[derive(!Discard)] pub struct Bad<T: Copy> { pub xs: Vec<u8, Malloc> }",
        "#[derive(!Discard)] pub struct Bad { pub next: Option<Box<Bad, Malloc>> }",
    ):
        try:
            generate(invalid, "model")
        except ValueError:
            continue
        raise ValueError(f"accepted unsupported declaration {invalid!r}")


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
            ("id: self.id,",
             "id: 0,",
             "test owned_round_trip ... FAILED", "test nested_codec ... ok"),
        ]
        for old, new, expected, site in cases:
            if baseline.count(old) != (2 if old == "id: self.id," else 1):
                raise ValueError(f"unexpected number of mutation sites for {old!r}")
            file.write_text(baseline.replace(old, new, 1))
            result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode == 0 or expected not in result.stdout or site not in result.stdout:
                raise ValueError(f"unexpected result after {new!r}\n{result.stdout}")
            print(f"{old} → {expected}", flush=True)

        # The second root literal belongs to the fused, statically checked codec.
        before, after = baseline.split("pub fn checked_round_trip")
        file.write_text(before + "pub fn checked_round_trip" + after.replace("id: self.id,", "id: 0,"))
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if (not result.returncode or "error[P0312]" not in result.stdout
                or "pub fn checked_round_trip" not in result.stdout):
            raise ValueError(f"unchecked writer mutation\n{result.stdout}")
        print("checked writer → error[P0312]", flush=True)

        file.write_text(baseline)
        enum = root / "tests/shapes/archived.prvb"
        source = enum.read_text()
        if source.count("data1: x,") != 1:
            raise ValueError("expected one active Code payload")
        enum.write_text(source.replace("data1: x,", "data1: x.wrapping_add(1),"))
        cmd[cmd.index("derived")] = "shapes"
        result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if (not result.returncode or "error[P0312]" not in result.stdout
                or "Self::restore" not in result.stdout):
            raise ValueError(f"unexpected enum mutation result\n{result.stdout}")
        print("enum payload → error[P0312]", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    check_grammar()
    for suite in ("schema", "shapes"):
        subprocess.run([sys.executable, HERE / "derive.py", HERE / f"tests/{suite}/model.prvb",
                        "--proverb", args.proverb, "--check"], check=True)
    print("Grammar checks passed and generated source is current", flush=True)
    if args.mutations:
        check_mutations(args.proverb)

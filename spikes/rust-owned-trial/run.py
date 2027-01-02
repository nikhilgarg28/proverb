"""Run the trial from a 64-bit Linux checkout with the Rust tools installed."""
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TRIAL = (HERE / "trial.prvb").read_text()
DECL = re.sub(r"\n    \{\n        let before = .*?\n    \}", ";", TRIAL, flags=re.S)
assert TRIAL.count("let before") == 4 and "let before" not in DECL
assert DECL.count('trusted "') == 4
BOUND = ", ok: @(cap <= 9223372036854775807)"
HEADER = (HERE / "header.prvb").read_text()
assert HEADER.count(BOUND) == 1


def driver(label, *args, status=0, errors=0):
    result = subprocess.run(
        ["cargo", "run", "--quiet", "-p", "proverb-driver", "--", *args],
        cwd=ROOT / "compiler", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True,
    )
    print(label, result.returncode, result.stdout, flush=True)
    assert result.returncode == status
    if errors:
        assert result.stdout.count("error[P0290]") == errors
        assert result.stdout.count("error[") == errors
    else:
        assert "Built " in result.stdout


def run(tmp):
    subprocess.run(["rustc", "--edition", "2024", HERE / "parts.rs", "-o", tmp / "parts"], check=True)
    subprocess.run([tmp / "parts"], check=True)
    unbounded = tmp / "unbounded.prvb"
    unbounded.write_text(HEADER.replace(BOUND, ""))
    driver("bounded", "run", HERE / "header.prvb")
    driver("no proof", "run", unbounded, status=42)
    driver("real Vec", "run", HERE / "actual.prvb")

    lib = tmp / "std"
    shutil.copytree(ROOT / "std", lib)
    with (lib / "lib.prvb").open("a") as f:
        f.write("\npub mod trial;\n")
    module = lib / "trial.prvb"
    module.write_text(TRIAL)
    driver("checked", "run", "--std", lib, HERE / "main.prvb")
    module.write_text(DECL)
    driver("declaration", "typecheck", "--std", lib, HERE / "main.prvb", status=1, errors=4)
    module.write_text("""use std::boxed::Box;
use std::alloc::Malloc;
pub trusted "Trial of returning a whole vector"
fn give_vec() -> Vec<u32, Malloc>;
pub trusted "Trial of returning a whole box"
fn give_box() -> Box<u32, Malloc>;
pub trusted "Trial of changing a whole vector"
fn change_vec(v: &mut Vec<u32, Malloc>);
pub trusted "Trial of changing a whole box"
fn change_box(b: &mut Box<u32, Malloc>);
""")
    tiny = tmp / "tiny.prvb"
    tiny.write_text("fn main() -> u32 { 0 }\n")
    driver("direct declaration", "typecheck", "--std", lib, tiny, status=1, errors=4)


if __name__ == "__main__":
    if sys.argv[1:] == ["--preflight"]:
        print("Four implementations, four bodyless controls, one capacity bound")
    else:
        with TemporaryDirectory(dir=HERE) as tmp:
            run(Path(tmp))

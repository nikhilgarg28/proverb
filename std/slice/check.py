"""Run against a freshly built proverb driver, e.g. python3 std/slice/check.py."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRIVER = ROOT / "compiler/target/debug/proverb"

# Ignore whitespace and the formatting of the opening brace only.
spec = (ROOT / "spec/slice.md").read_text()
source = (ROOT / "std/slice/slice.prvb").read_text()
declared = "\n".join(re.findall(r"^```\n(.*?)^```", spec, re.M | re.S))
implemented = "\n".join(re.findall(r"^pub fn .*?(?=\s*\{\n    \S)", source, re.M | re.S))
if not declared or declared.split() != implemented.split():
    sys.exit("spec/slice.md and std::slice signatures differ")

IMPORT = "use std::slice::{is_empty, has_index, has_range, at, first, get_copy};"
CLIENT = IMPORT + """

fn read<T: Copy>(s: &[T], i: usize) -> (v: T) needs(@(i < s.len())) gives(@(v === s[i])) {
    at(&s, i)
}

fn guarded<T: Copy>(s: &[T], i: usize, fallback: T) -> T {
    if has_index(&s, i) { read(&s, i) } else { fallback }
}

fn extent<T>(s: &[T], i: usize, j: usize) -> usize {
    if has_range(&s, i, j) { s[i..j].len() } else { 0 }
}

fn main() -> u32 {
    let a = [3u32, 42u32, 5u32];
    let s = &a[1..2];
    if !is_empty(&a[0..0]) {
        return 1;
    }
    if is_empty(&s) {
        return 2;
    }
    if !has_range(&s, 1, 1) {
        return 3;
    }
    if has_range(&s, 1, 0) {
        return 4;
    }
    if has_range(&s, 0, 2) {
        return 5;
    }
    if has_index(&s, 1) {
        return 6;
    }
    if has_index(&s, 0) {
        if first(&s) != 42 {
            return 7;
        }
        if read(&s, 0) != 42 {
            return 8;
        }
    } else {
        return 9;
    }
    match get_copy(&s, 1) {
        Some(_) => 10,
        None => match get_copy(&s, 0) {
            None => 11,
            Some(x) => x,
        },
    }
}
"""

# Each mutant drops a necessary fact or claims a false one.
REJECT = [
    "fn bad(s: &[u32], i: usize) -> u32 { at(&s, i) }",
    "fn bad(s: &[u32]) -> u32 { first(&s) }",
    "fn bad(s: &[u32]) -> u32 { at(&s, s.len()) }",
    "fn bad(s: &[u32]) -> (r: bool) gives(@(r <==> 0 < s.len())) { is_empty(&s) }",
]

with tempfile.TemporaryDirectory() as tmp:
    case = Path(tmp) / "client.prvb"
    case.write_text(CLIENT)
    for backend in sys.argv[1:] or ["c", "cranelift", "llvm"]:
        run = subprocess.run([DRIVER, "run", "--loose", case, "--backend", backend], cwd=tmp)
        if run.returncode != 42:
            sys.exit(f"{backend} returned {run.returncode}, expected 42")
    for bad in REJECT:
        case.write_text(IMPORT + "\n" + bad + "\n")
        run = subprocess.run([DRIVER, "check", "--loose", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0312" not in run.stderr + run.stdout:
            sys.exit(f"expected proof rejection for {bad}\n{run.stdout}{run.stderr}")
print("Slice signatures, execution and proof rejections passed")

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

IMPORT = "use std::slice::{" + ", ".join(re.findall(r"^pub fn (\w+)", source, re.M)) + "};"
CLIENT = IMPORT + """

fn read<T: Copy>(s: &[T], i: usize) -> (v: T) needs(@(i < s.len())) gives(@(v === s[i])) {
    at(&s, i)
}

fn reborrow<T: ?Discard>(s: &[T], mid: usize) -> (a: &[T], b: &[T])
    needs(@(mid <= s.len()))
    gives(@(a === s[..mid]), @(b === s[mid..]))
{
    let (l, r) = &split_at(&s, mid);
    (l, r)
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
    "fn bad(s: &mut [u32], i: usize) needs(@(0 < s.len())) { swap(&mut s, 0, i); }",
    "fn bad(s: &mut [u32]) { let n = s.len(); set(&mut s, n, 1); }",
    "fn bad(s: &mut [u32]) { let (e,r) = &mut split_first_mut(&mut s); e = 0; }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) gives(@(final!(s) === s)) { set(&mut s, 0, 2); }",
    "fn bad(s: &mut [u32], i: usize) { let e = &mut at_mut(&mut s, i); e = 2; }",
    "fn bad(s: &mut [u32]) { let e = &mut first_mut(&mut s); e = 2; }",
    "fn bad(s: &mut [u32]) needs(@(0 < s.len())) { let e = &mut last_mut(&mut s, 0); e = 2; }",
    "fn bad(s: &mut [u32], mid: usize) -> usize { let (a,b) = &mut split_at_mut(&mut s,mid); a.len() }",
    "fn bad(s: &[u32]) -> usize { last_index(&s) }",
    "fn bad(s: &[u32]) -> u32 needs(@(0 < s.len())) { last(&s, 0) }",
    "fn bad(s: &[u32], i: usize) -> usize { let (a,b) = &split_at(&s,i); a.len() }",
    "fn bad(s: &[u32]) -> u32 { let (x,r) = &split_first(&s); x }",
    "fn bad(s: &[u32]) -> usize { let (a,b,c) = &split_around(&s,1,0); b.len() }",
    "fn bad(s: &[u32], i: usize) -> u32 { at(&s, i) }",
    "fn bad(s: &[u32]) -> u32 { first(&s) }",
    "fn bad(s: &[u32]) -> u32 { at(&s, s.len()) }",
    "fn bad(s: &[u32]) -> (r: bool) gives(@(r <==> 0 < s.len())) { is_empty(&s) }",
]


def parity(tmp, mutable=False):
    stem = "mutable" if mutable else "reference"
    oracle = Path(tmp) / stem
    subprocess.run(["rustc", "--edition=2024", ROOT / f"std/slice/{stem}.rs",
                    "-o", oracle], check=True)
    rows = subprocess.check_output([oracle], text=True).splitlines()
    if len(rows) != (45 if mutable else 30):
        sys.exit("incomplete Rust split matrix")
    if mutable:
        program = (ROOT / "std/slice/mutable.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n"
        calls = (
            ["endpoints("] + ["indexed("] * 5
            + ["exchange("] * 9 + ["run_cut("] * 30
        )
    else:
        program = (ROOT / "std/slice/parity.prvb.in").read_text()
        program += "\nfn main() -> u32 {\n    let data = [13u32, 29u32, 41u32];\n"
        calls = ["partition(&data[..], "] * 30
    for index, (call, row) in enumerate(zip(calls, rows, strict=True), 101):
        args = ", ".join(row.split())
        program += f"    if !{call}{args}) {{ return {index}; }}\n"
    return program + "    42\n}\n"


with tempfile.TemporaryDirectory() as tmp:
    case = Path(tmp) / "client.prvb"
    for name, program in [
        ("client", CLIENT),
        ("Rust parity", IMPORT + "\n" + parity(tmp)),
        ("Mutable Rust parity", IMPORT + "\n" + parity(tmp, mutable=True)),
    ]:
        case.write_text(program)
        for backend in sys.argv[1:] or ["c", "cranelift", "llvm"]:
            run = subprocess.run([DRIVER, "run", "--loose", case, "--backend", backend], cwd=tmp)
            if run.returncode != 42:
                sys.exit(f"{name} on {backend} returned {run.returncode}, expected 42")
    for bad in REJECT:
        case.write_text(IMPORT + "\n" + bad + "\n")
        run = subprocess.run([DRIVER, "check", "--loose", case], cwd=tmp,
                             capture_output=True, text=True)
        if run.returncode == 0 or "P0312" not in run.stderr + run.stdout:
            sys.exit(f"expected proof rejection for {bad}\n{run.stdout}{run.stderr}")
print("Slice signatures, Rust parity, execution and proof rejections passed")

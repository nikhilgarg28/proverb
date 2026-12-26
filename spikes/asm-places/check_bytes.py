"""Compare the printed Lean code with two shipped libraries, instruction by instruction.

usage: check_bytes.py PRINTED X86_OBJECT RISCV_OBJECT
Padding between instructions is ignored. Needs llvm-mc and llvm-objdump.
"""
import re, subprocess, sys, tempfile, os

def objdump(path, attrs, sym):
    t = subprocess.run(["llvm-objdump-18", "-d", "-r", *attrs, path], capture_output=True, text=True, check=True).stdout
    rows, on = [], sym is None
    for line in t.splitlines():
        m = re.match(r"^[0-9a-f]+ <(.*)>:$", line)
        if m:
            on = on or m[1] == sym
            continue
        m = re.match(r"^\s*([0-9a-f]+):\s((?:[0-9a-f]{2,8} )+)\s*(\S+)\s*(.*)$", line)
        if on and m and "R_" not in line:
            rows.append((int(m[1], 16), m[2].replace(" ", ""), m[3], m[4]))
    return [r for r in rows if not re.match(r"nop|int3|c\.nop", r[2])]

def assemble(text, triple, attr):
    d = tempfile.mkdtemp()
    s, o = os.path.join(d, "a.s"), os.path.join(d, "a.o")
    open(s, "w").write(text)
    subprocess.run(["llvm-mc-18", f"--triple={triple}", *attr, "--filetype=obj", s, "-o", o], check=True)
    return o

def show(tag, mine, theirs):
    # Jumps are compared by which instruction they reach, since the library pads.
    def norm(rows):
        at = {r[0]: i for i, r in enumerate(rows)}
        out = []
        for a, b, m, args in rows:
            t = re.search(r"0x([0-9a-f]+) <", args) if m.startswith("j") or m.startswith("b") else None
            out.append((m, at.get(int(t[1], 16))) if t else b)
        return out
    a, b = norm(mine), norm(theirs)
    print(f"{tag}: {len(a)} instructions written, {len(b)} shipped,", "same" if a == b else "DIFFERENT")
    for x, y, r, q in zip(a, b, mine, theirs):
        if x != y: print("  ", x, r[2:], "|", y, q[2:])
    return a == b

printed, x86, rv = sys.argv[1:]
a, b = open(printed).read().split("# riscv64\n")
ok = show("x86-64  _gcry_mpih_add_n", objdump(assemble(a, "x86_64", []), [], None), objdump(x86, [], "_gcry_mpih_add_n"))
at = ["--mattr=+m,+a,+c"]
ok &= show("riscv64 __gmpn_addmul_1", objdump(assemble(b, "riscv64", at), at, None), objdump(rv, at, "__gmpn_addmul_1"))
sys.exit(not ok)

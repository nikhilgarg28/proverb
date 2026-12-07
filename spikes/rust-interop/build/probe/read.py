"""Read PROVERB_LAYOUTS back from the probe's object file: nothing is run, so the
same works for any target rustc can compile for."""
import os, struct, subprocess, sys, tempfile
lib = sys.argv[1]
names = sys.argv[2:]
out = subprocess.run(["nm", "-A", "--defined-only", lib], capture_output=True, text=True).stdout
member = next(l.split(":")[1] for l in out.splitlines() if l.endswith(" PROVERB_LAYOUTS"))
tmp = tempfile.mkdtemp()
subprocess.run(["ar", "x", os.path.abspath(lib), member], check=True, cwd=tmp)
obj = os.path.join(tmp, member)
line = next(l for l in subprocess.run(["objdump", "-t", obj], capture_output=True, text=True).stdout.splitlines()
            if l.endswith(" PROVERB_LAYOUTS"))
f = line.split(); off, section, size = int(f[0], 16), f[3], int(f[4], 16)
raw = subprocess.run(["objcopy", "-O", "binary", f"--only-section={section}", obj, "/dev/stdout"], capture_output=True).stdout
vals = struct.unpack(f"<{size // 8}Q", raw[off:off + size])
for n, s, a in zip(names, vals[::2], vals[1::2]): print(f"  {n}: size {s}, align {a}")

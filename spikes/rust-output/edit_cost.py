"""One warm rebuild per command after one body changes in the printed migration."""
from trials import Q, WORK, run
from time import perf_counter

root = WORK/"out/leveldb"
file = root/"util/hash.rs"
source = file.read_bytes()
edit = source.replace(b"0xc6a4a793u32", b"0xc6a4a791u32")
assert source != edit and len(source) == len(edit)
modes = [("check",), ("build",), ("build","--release")]

def measure(args):
    start = perf_counter()
    p = run(Q, *args, "--offline", "--locked", cwd=root, env={"RUSTFLAGS":"-Dwarnings"})
    elapsed = perf_counter() - start
    assert "Finished" in p.stdout
    print(*args, f"wall {elapsed:.3f}s", p.stdout.splitlines()[-1].strip(),
          "waited" if "Blocking" in p.stdout else "", flush=True)
    return "leveldb v0." in p.stdout

print("warm up", flush=True)
for args in modes:
    measure(args)
try:
    file.write_bytes(edit)
    print("one body changed", flush=True)
    for args in modes:
        assert measure(args), args
finally:
    file.write_bytes(source)
print("restored", flush=True)
p = run(Q,"run","--release","--offline","--locked","--","hash",cwd=root,
        env={"RUSTFLAGS":"-Dwarnings"})
print("restored hash", p.returncode)

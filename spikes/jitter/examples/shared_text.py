"""Linux feasibility test for sharing one Jitter body outside the fork server.
Requires Python 3, cc and a matching release build. No production loader changes.
"""
import ctypes
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def worker(path, revision):
    lib = ctypes.CDLL(str(path))
    word = ctypes.c_uint64
    fn = ctypes.CFUNCTYPE(word, word)
    target = fn(lambda arg: arg + revision)
    lib.set_leaf.argtypes = [fn]
    lib.set_leaf.restype = None
    lib.set_leaf(target)
    lib.jitter_body_shared.argtypes = [word]
    lib.jitter_body_shared.restype = word
    print(lib.jitter_body_shared(40), flush=True)
    # Keep the mappings resident until every process has executed its version.
    sys.stdin.readline()


def text_mapping(pid, path):
    blocks = re.split(r"(?m)(?=^[0-9a-f]+-[0-9a-f]+ )", Path(f"/proc/{pid}/smaps").read_text())
    block = next(b for b in blocks if b and " r-xp " in b.splitlines()[0] and b.splitlines()[0].endswith(str(path)))
    start, _, offset, device, inode, _ = block.splitlines()[0].split(maxsplit=5)
    sizes = dict(re.findall(r"(?m)^(\w+):\s+(\d+) kB", block))
    return {"address": start.split("-")[0], "file": [device, inode, offset],
            "shared_code_kib": int(sizes["Shared_Clean"]) + int(sizes["Shared_Dirty"]),
            "private_code_kib": int(sizes["Private_Clean"]) + int(sizes["Private_Dirty"])}


def run(binary, root):
    cache = root / "cache"
    program = root / "example.jit"
    program.write_text("shared = call leaf | add 1\nleaf = add 0\n")
    subprocess.run([binary, "--program", program, "--cache", cache, "--cache-backend", "files", "--warm-only", "--prefetch", "shared"],
                   check=True, stdout=subprocess.DEVNULL)
    # The fixture's cache records contain a 32-byte checksum, then ELF or IR.
    objects = [f.read_bytes()[32:] for f in cache.iterdir() if f.is_file()]
    obj = root / "shared.o"
    obj.write_bytes(next(data for data in objects if data.startswith(b"\x7fELF")))
    gate = root / "gate.c"
    gate.write_text("""
        typedef unsigned long (*fn)(unsigned long);
        static fn leaf;
        void set_leaf(fn f) { leaf = f; }
        unsigned long jitter_call_leaf(unsigned long x) { return leaf(x); }
    """)
    path = root / "common.so"
    subprocess.run(["cc", "-fPIC", "-shared", "-Wl,-z,text,-z,defs,-z,now,-z,relro",
                    obj, gate, "-o", path], check=True)
    processes = []
    try:
        for revision in range(1, 9):
            processes.append(subprocess.Popen([sys.executable, __file__, "--worker", path, str(revision)],
                                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
        values = [int(p.stdout.readline()) for p in processes]
        assert values == list(range(42, 50))
        maps = [text_mapping(p.pid, path) for p in processes]
        assert all(m["file"] == maps[0]["file"] for m in maps)
        assert all(m["shared_code_kib"] > 0 and m["private_code_kib"] == 0 for m in maps)
        print(json.dumps({"processes": len(maps), "distinct_load_addresses": len({m["address"] for m in maps}),
                          "results": values, "shared_text_kib_per_mapping": maps[0]["shared_code_kib"],
                          "private_text_kib_total": sum(m["private_code_kib"] for m in maps)}, indent=2))
    finally:
        for p in processes:
            p.communicate(timeout=10)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--worker"]:
        worker(Path(sys.argv[2]), int(sys.argv[3]))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(Path(sys.argv[1] if len(sys.argv) > 1 else "target/release/jitter").resolve(), Path(tmp).resolve())

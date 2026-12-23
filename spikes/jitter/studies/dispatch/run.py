import ctypes as c, sys, os, struct, statistics, random, subprocess, re
from pathlib import Path
from time import perf_counter_ns as now

P, S, U, N, Q = c.c_void_p, c.c_char_p, c.c_uint32, c.c_size_t, c.c_uint64
llvm = c.CDLL("libLLVM-19.so")


def api(name, ret, *args):
    f = getattr(llvm, "LLVM" + name)
    f.argtypes = args
    f.restype = ret
    return f


for key in ["TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser"]:
    api("InitializeX86" + key, None)()


def check(err):
    if err:
        raise RuntimeError(api("GetErrorMessage", S, P)(err).decode())


lookup = api("OrcLLJITLookup", P, P, P, S)
create_buf = api("CreateMemoryBufferWithMemoryRangeCopy", P, S, N, S)
add_obj = api("OrcLLJITAddObjectFileWithRT", P, P, P, P)
new_track = api("OrcJITDylibCreateResourceTracker", P, P)
remove = api("OrcResourceTrackerRemove", P, P)
release = api("OrcReleaseResourceTracker", None, P)
repeat = c.CDLL("./timing.so").repeat
repeat.argtypes = [P, U]
repeat.restype = Q


class Engine:
    def __init__(self):
        self.jit = P()
        jit = self.jit
        check(api("OrcCreateLLJIT", P, P, P)(c.byref(jit), None))
        self.jd = api("OrcLLJITGetMainJITDylib", P, P)(jit)
        gen = P()
        check(
            api(
                "OrcCreateDynamicLibrarySearchGeneratorForProcess", P, P, c.c_char, P, P
            )(c.byref(gen), b"\x00", None, None)
        )
        api("OrcJITDylibAddGenerator", None, P, P)(self.jd, gen)

    def addr(self, name):
        a = Q()
        check(lookup(self.jit, c.byref(a), name.encode()))
        return a.value

    def add(self, data, entry):
        rt = new_track(self.jd)
        buf = create_buf(data, len(data), b"study.o")
        check(add_obj(self.jit, rt, buf))
        return rt, self.addr(entry)

    def dispose(self):
        check(api("OrcDisposeLLJIT", P, P)(self.jit))


def report(label, ns):
    print(
        label,
        "median",
        round(statistics.median(ns) / 1000, 4),
        "us p95",
        round(sorted(ns)[int(len(ns) * 0.95)] / 1000, 4),
        "us",
        flush=True,
    )


variants = ["direct", "boundary", "indirect"]
jit = {k: Engine() for k in variants}
addresses = {}
calls = [tuple(map(int, s.split())) for s in Path("calls.txt").read_text().splitlines()]
bodies = []
for k, engine in jit.items():
    rt, ptr = engine.add(Path(k + ".o").read_bytes(), "bench")
    release(rt)
    addresses[k] = ptr
    base = engine.addr("pv_f0")
    text = bytearray(c.string_at(base, Path("direct.text").stat().st_size))
    for offset, i in calls:
        use_stub = k == "indirect" or (k == "boundary" and i == 99)
        target = base + offset + 4 + struct.unpack_from("<i", text, offset)[0]
        assert text[offset - 1] == 0xE8
        assert target == engine.addr(("gate" if use_stub else "pv_f") + str(i)), (
            k,
            i,
            hex(target),
        )
        if use_stub:
            assert c.string_at(target, 2) == b"\xff\x25"
            assert target + 6 + struct.unpack("<i", c.string_at(target + 2, 4))[
                0
            ] == engine.addr(f"slot{i}")
            assert Q.from_address(engine.addr(f"slot{i}")).value == engine.addr(
                f"pv_f{i}"
            )
        text[offset : offset + 4] = b"\0" * 4
    bodies.append(text)
    assert repeat(ptr, 1) == 99
print(
    "Resolved all 100 calls in each variant. Text identical after masking only the 100 call displacements:",
    bodies[0] == bodies[1] == bodies[2],
)
print(
    "Mismatched bytes (other relocations included)",
    [sum(x != y for x, y in zip(bodies[0], b)) for b in bodies],
)
for offset in map(int, Path("got.txt").read_text().split()):
    for body in bodies:
        body[offset : offset + 4] = bytes(4)
print(
    "After masking call and data relocation displacements, differences:",
    [sum(x != y for x, y in zip(bodies[0], b)) for b in bodies],
)
assert bodies[0] == bodies[1] == bodies[2]
for name in ["regular", "fixed"]:
    so = c.CDLL("./" + name + ".so")
    base = c.cast(so.pv_f0, P).value
    text = bytearray(c.string_at(base, len(bodies[0])))
    assert so.bench(0) == 99
    for pc, i in calls:
        assert (
            base + pc + 4 + struct.unpack_from("<i", text, pc)[0]
            == c.cast(getattr(so, "pv_f" + str(i)), P).value
        )
        text[pc : pc + 4] = bytes(4)
    for pc in map(int, Path("got.txt").read_text().split()):
        text[pc : pc + 4] = bytes(4)
    diff = [(hex(x), hex(y)) for x, y in zip(text, bodies[0]) if x != y]
    print(
        "GNU shared library",
        name,
        "normalized differences vs ORC",
        len(diff),
        set(diff),
    )
samples = {k: [] for k in variants}
n = 5000
random.seed(431)
for iteration in range(110):
    random.shuffle(variants)
    for k in variants:
        start = now()
        result = repeat(addresses[k], n)
        elapsed = now() - start
        assert result == 99 * n + n * (n - 1) // 2
        if iteration >= 9:
            samples[k].append(elapsed / n)
for k, v in samples.items():
    report(k + " 100 calls per traversal", v)
engine = jit["boundary"]
slot = Q.from_address(engine.addr("slot99"))
old = slot.value
ptr = addresses["boundary"]
leaf = Path("leaf.o").read_bytes()
lat = []
for i in range(321):
    start = now()
    rt, slot.value = engine.add(leaf, "replacement")
    result = repeat(ptr, 1)
    elapsed = now() - start
    assert result == 100
    slot.value = old
    assert repeat(ptr, 1) == 99
    check(remove(rt))
    release(rt)
    if i >= 20:
        lat.append(elapsed)
report("ORC add precompiled leaf + lookup + swap + traverse", lat)
for e in jit.values():
    e.dispose()
if len(sys.argv) > 1:
    run = subprocess.run(
        [sys.argv[1], "--stdin"],
        input="a.prvb\n" * 510 + "b.prvb\na.prvb\n",
        text=True,
        capture_output=True,
        check=True,
    )
    assert not run.stderr, run.stderr
    rows = run.stdout.splitlines()
    assert (
        "b.prvb -> 100" in rows[-5]
        and '["f99"]' in rows[-3]
        and "a.prvb -> 99" in rows[-2]
    ), rows[-6:]
    durations = re.findall("run incl. lazy compile ([.0-9]+)(ns|µs|ms)", run.stdout)
    assert len(durations) == 512
    report(
        "Original prototype warm run with session bookkeeping",
        [
            float(t) * {"ns": 1, "µs": 1000, "ms": 1e6}[unit]
            for t, unit in durations[9:-2]
        ],
    )

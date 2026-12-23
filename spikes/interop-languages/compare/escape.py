"""python escape.py <original> <ported>: MarkupSafe's escaping and the mask of
websockets. Each argument is a directory with the two built packages."""
import importlib.util, pathlib, random, sys, sysconfig, timeit

suffix = sysconfig.get_config_var("EXT_SUFFIX")


def load(path):
    spec = importlib.util.spec_from_file_location(path.name.removesuffix(suffix), path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


original, ported = (
    (load(p / f"markupsafe/src/markupsafe/_speedups{suffix}")._escape_inner,
     load(p / f"websockets/src/websockets/speedups{suffix}").apply_mask)
    for p in map(pathlib.Path, sys.argv[1:]))


def time(f, *args):
    calls = max(5, int(0.02 / max(timeit.timeit(lambda: f(*args), number=20) / 20, 1e-8)))
    return min(timeit.repeat(lambda: f(*args), number=calls, repeat=7)) / calls * 1e9


random.seed(1)
for i in range(30000):
    letters = "ab<>&\"'" + ("é" if i % 4 else "") + ("€" if i % 4 > 1 else "") + ("😀" if i % 4 > 2 else "")
    s = "".join(random.choices(letters, k=random.randrange(60)))
    assert original[0](s) == ported[0](s), s
    data, key = random.randbytes(random.randrange(80)), random.randbytes(4)
    assert original[1](data, key) == ported[1](data, key), (data, key)
print("escape and mask in Python: the same on 30,000 inputs")
for name, s in (("plain", "hello world " * 100), ("html", '<a href="x">hello</a> ' * 60), ("wide", "<b>é€ hello</b> " * 60)):
    print(f"  escape {len(s)} characters, {name}: C {time(original[0], s):.0f} ns, Proverb {time(ported[0], s):.0f} ns")
for n in (64, 1024, 65536):
    print(f"  mask {n} bytes: C {time(original[1], bytes(n), b'abcd'):.0f} ns, Proverb {time(ported[1], bytes(n), b'abcd'):.0f} ns")

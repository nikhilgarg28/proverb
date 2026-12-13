"""Run the *same* Proverb ELF object via cc and via LLVM ORC LLJIT.
Linux x86-64 with LLVM 19. Only run on trusted, local inputs.
Usage: python3 compare.py /path/to/proverb-checkout /path/to/proverb-binary
"""

import ctypes as c
import hashlib, os, resource, signal, subprocess, sys, tempfile
from pathlib import Path


def in_memory(obj, n):
    llvm = c.CDLL(os.environ.get("PROVERB_LLVM_LIBRARY", "libLLVM-19.so"))
    P, S, U, N = c.c_void_p, c.c_char_p, c.c_uint32, c.c_size_t

    def api(name, ret, *args):
        f = getattr(llvm, "LLVM" + name)
        f.restype = ret
        f.argtypes = args
        return f

    for name in ("TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser"):
        api("InitializeX86" + name, None)()

    def check(e):
        if e:
            raise RuntimeError(api("GetErrorMessage", S, P)(e).decode())

    jit, gen, addr = P(), P(), c.c_uint64()
    check(api("OrcCreateLLJIT", P, P, P)(c.byref(jit), None))
    try:
        dylib = api("OrcLLJITGetMainJITDylib", P, P)(jit)
        prefix = api("OrcLLJITGetGlobalPrefix", c.c_char, P)(jit)
        check(
            api(
                "OrcCreateDynamicLibrarySearchGeneratorForProcess", P, P, c.c_char, P, P
            )(c.byref(gen), prefix, None, None)
        )
        api("OrcJITDylibAddGenerator", None, P, P)(dylib, gen)
        buf = api("CreateMemoryBufferWithMemoryRangeCopy", P, S, N, S)(
            obj, len(obj), b"demo.o"
        )
        check(api("OrcLLJITAddObjectFile", P, P, P, P)(jit, dylib, buf))
        check(api("OrcLLJITLookup", P, P, P, S)(jit, c.byref(addr), b"bench"))
        print(c.CFUNCTYPE(U, U)(addr.value)(n))
    finally:
        check(api("OrcDisposeLLJIT", P, P)(jit))


def observe(args):
    proc = subprocess.run(args, capture_output=True, timeout=15)
    if proc.returncode not in (0, -signal.SIGABRT):
        raise RuntimeError((args, proc.returncode, proc.stderr))
    return proc.returncode, proc.stdout, proc.stderr


def compare(repo, driver, root):
    cases = [
        (name, (repo / "perf/runtime" / name / "idiomatic.prvb").read_text(), n, value)
        for name, n, value in [
            ("fibonacci", 12, 144),
            ("collatz", 100, 3142),
            ("ackermann", 4, 125),
        ]
    ]
    generic = (
        (repo / "compiler/crates/elab/tests/generic-max-u32.prvb")
        .read_text()
        .split("fn main()")[0]
    )
    cases += [
        (
            "generic",
            generic + "\npub extern fn bench(n: u32) -> u32 { max<u32>(n, 42) }\n",
            7,
            42,
        ),
        ("overflow", "pub extern fn bench(n: u32) -> u32 { n + 1 }\n", 2**32 - 1, None),
    ]
    src = root / "input"
    src.mkdir()
    obj, exe, caller = root / "out.o", root / "out", root / "caller.c"
    caller.write_text("""#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
extern uint32_t bench(uint32_t);
int main(int argc, char **argv) {
    printf("%u\\n",bench((uint32_t)strtoul(argv[1],NULL,10)));
    return 0;
}
""")
    for name, text, n, value in cases:
        (src / "main.prvb").write_text(text)
        for backend, profile in [
            ("cranelift", "dev"),
            ("llvm", "dev"),
            ("llvm", "release"),
        ]:
            subprocess.run(
                [
                    driver,
                    "build",
                    "--loose",
                    src,
                    "--emit",
                    "obj",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                    "-o",
                    obj,
                ],
                check=True,
                stdout=subprocess.DEVNULL,
            )
            data = obj.read_bytes()
            subprocess.run(["cc", caller, obj, "-o", exe], check=True)
            a = observe([exe, str(n)])
            b = observe([sys.executable, __file__, "--orc", obj, str(n)])
            assert data == obj.read_bytes()
            assert a == b, (name, backend, profile, a, b)
            if value is None:
                assert a[0] == -signal.SIGABRT and b"overflow" in a[2], a
            else:
                assert a[0] == 0 and int(a[1]) == value, a
            print(
                name,
                backend,
                profile,
                hashlib.sha256(data).hexdigest()[:12],
                value if value != None else "SIGABRT",
                flush=True,
            )


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if sys.argv[1] == "--orc":
        in_memory(Path(sys.argv[2]).read_bytes(), int(sys.argv[3]))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            compare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(tmp))

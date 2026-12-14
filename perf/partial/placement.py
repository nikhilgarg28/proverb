"""Check shared generics and copies with live sources on x86-64 ELF."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import tempfile

from forward import implementations, output


def check_results(obj, names):
    # Different operands catch an invalid reuse of the original array's
    # storage. The unsigned result also checks wrapping at both extremes.
    source = "#include <stdint.h>\n"
    for name in names:
        source += f"extern uint32_t {name}(uint32_t, uint32_t);\n"
    source += """
int main(void) {
    uint32_t values[] = {0, 1, 31, 0x80000000u, 0xffffffffu};
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) {
        uint32_t x = values[i], y = values[j];
"""
    for i, name in enumerate(names, 1):
        source += f"        if ({name}(x, y) != x + y) return {i};\n"
    source += "    }\n    return 0;\n}\n"
    exe = obj.with_suffix(".exe")
    subprocess.run(["cc", "-O2", "-no-pie", "-x", "c", "-", "-x", "none", obj,
                    "-o", exe], input=source, text=True, check=True)
    status = subprocess.run([exe]).returncode
    if status:
        case = names[status - 1] if 0 < status <= len(names) else f"exit {status}"
        raise ValueError(f"{obj.stem} failed runtime check for {case}")
    print(obj.stem, len(names) * 25, "runtime calls passed")


def local_calls(obj):
    # Follow the actual calls, including Cranelift's unresolved local
    # relocations. Two distinct type adapters must use the same body.
    calls = defaultdict(set)
    for line in output("objdump", "-dr", "--no-show-raw-insn", obj).splitlines():
        if m := re.match(r"^[0-9a-f]+ <([^>]+)>:$", line):
            caller = m[1]
        elif m := re.search(r"R_X86_64_PLT32\s+(pv_f[0-9]+)-0x0*4$|"
                             r"\bcall\w*\s+[0-9a-f]+ <(pv_f[0-9]+)>$", line):
            calls[caller].add(m[1] or m[2])

    return calls


def check_sharing(obj):
    calls = local_calls(obj)
    bodies = set()
    for name, expected in [("control", 1), ("both", 1), ("split_round", 2)]:
        entry, = calls[name]
        targets = Counter(t for adapter in calls[entry] for t in calls[adapter])
        common = {t for t, count in targets.items() if count == 2}
        if len(common) != expected or bodies.intersection(common):
            raise ValueError(f"{name} expected {expected} distinct shared bodies, got {targets}")
        bodies.update(common)
        print(obj.stem, name, "shared bodies", *sorted(common))


def check_bound_sharing(obj):
    calls = local_calls(obj)
    bodies = set()
    for prefix, suffix in [("", ""), ("", "_direct"), ("empty_", ""), ("contract_", "")]:
        adapters = set()
        destinations = set()
        for kind in BOUND_CASES:
            entry, = calls[prefix + kind + suffix]
            adapter, = (callee for callee in calls[entry] if calls[callee])
            body, = calls[adapter]
            adapters.add(adapter)
            destinations.add(body)
        if (len(adapters) != len(BOUND_CASES) or len(destinations) != 1
                or destinations.intersection(bodies)):
            raise ValueError(f"{obj.stem}: expected independent adapters to one body")
        bodies.update(destinations)
        print(obj.stem, *sorted(adapters), "share", *destinations)


BOUND_CASES = ("projected", "wrapped", "primitive")
CONSTRUCTION_CASES = tuple(prefix + name for prefix in ("empty_", "contract_")
                           for name in BOUND_CASES)

# Maximum measured extra bytes in the Cranelift implementation, excluding
# its identical entry adapter. LLVM must match the direct controls.
VIEW_CASES = {
    "record_read": 15, "record_write": 20, "array_write": 34,
    "slice_read": 51, "slice_write": 117,
}


def check_views(obj, backend):
    implementation = implementations(obj)
    for name, limit in VIEW_CASES.items():
        actual = implementation(name)
        control = implementation(name + "_direct")
        size = sum(map(len, actual[0]))
        direct = sum(map(len, control[0]))
        print(obj.stem, name, size, "bytes vs", direct, "direct")
        if actual == control:
            continue
        if (backend != "cranelift" or size - direct > limit
                or actual[0][:-1] != control[0][:-1] or actual[1] != control[1]):
            raise ValueError(f"{obj.stem} {name} exceeds its release control")



def check_bound_release(obj):
    implementation = implementations(obj)
    for name in (*BOUND_CASES, *CONSTRUCTION_CASES):
        actual = implementation(name)
        if actual != implementation(name.split("_")[-1] + "_direct"):
            raise ValueError(f"{obj.stem} {name} differs from its direct control")
        size = "+".join(str(len(code)) for code in actual[0])
        print(obj.stem, name, size, "bytes identical")


def check_release(obj, names):
    implementation = implementations(obj)
    control = implementation("control")
    for name in names:
        actual = implementation(name)
        same = actual == control
        size = "+".join(str(len(code)) for code in actual[0])
        print(obj.stem, name, size, "bytes", "identical" if same else "different")
        if not same and not (obj.stem == "separate-release-cranelift"
                             and name in {"opening", "closing", "split_round"}):
            raise ValueError(f"{obj.stem} {name} differs from its direct control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for case in ("shared", "separate", "bound", "borrowed"):
            names = ["control", "both", "split_round"]
            if case == "separate":
                names += ["opening", "closing"]
            elif case in ("bound", "borrowed"):
                entries = BOUND_CASES if case == "bound" else VIEW_CASES
                names = [n + suffix for n in entries for suffix in ("", "_direct")]
                if case == "bound":
                    names.extend(CONSTRUCTION_CASES)
            source = Path(__file__).with_name(case + ".prvb")
            for profile in ("release", "dev"):
                for backend in ("llvm", "cranelift"):
                    obj = Path(tmp) / f"{case}-{profile}-{backend}.o"
                    subprocess.run([args.compiler.resolve(), "build", source, "--chapter13",
                                    "--profile", profile, "--backend", backend,
                                    "--emit", "obj", "-o", obj], check=True)
                    check_results(obj, names)
                    if case == "borrowed":
                        if profile == "release":
                            check_views(obj, backend)
                    elif case == "bound":
                        if profile == "release":
                            check_bound_release(obj)
                        else:
                            check_bound_sharing(obj)
                    elif profile == "release":
                        check_release(obj, names)
                    elif case == "shared":
                        check_sharing(obj)


if __name__ == "__main__":
    main()

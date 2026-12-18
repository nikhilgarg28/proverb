"""Measure one edited Rust function through three real execution paths."""

import argparse
import hashlib
import itertools
import json
import os
import random
import re
import statistics
import struct
import subprocess as sp
import sys
import tarfile
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROBE = (HERE / "probe.rs").read_text()
REGEX = "regex-automata-0.4.13"
REGEX_HASH = "5276caf25ac86c8d810222b3dbb938e512c55c6831a10f3e6ed1c93b84041f1c"
SYSROOT = Path(sp.check_output(["rustc", "--print", "sysroot"], text=True).strip())
RUSTC = str(SYSROOT / "bin/rustc")
CARGO = str(SYSROOT / "bin/cargo")
FLAGS = [
    "--edition=2021",
    "--crate-name=unit",
    "--crate-type=lib",
    "--emit=obj",
    "-Cpanic=abort",
    "-Copt-level=0",
    "-Cdebuginfo=0",
    "-Ccodegen-units=1",
    "-o",
    "-",
    "-",
]
MODES = ["lazy", "prefetch", "aot-wild", "aot-lld"]
CARGOS = ["cargo-wild", "cargo-lld"]
MAGIC = b"EDITLCK1"
# '0x314b434c54494445' encoded little-endian
assert struct.pack("<Q", 0x314B434C54494445) == MAGIC
now = time.monotonic_ns


def command(args, **kw):
    result = sp.run(args, check=False, capture_output=True, **kw)
    if result.returncode:
        print(
            (result.stdout + result.stderr)[-3200:].decode(errors="replace"),
            file=sys.stderr,
        )
        result.check_returncode()
    return result


def markers(blob, start, tag):
    found = [
        struct.unpack_from("<QQQ", blob, m.end()) for m in re.finditer(MAGIC, blob)
    ]
    assert [n for n, _, _ in found] == [1, tag, 3], (found, blob[-350:])
    ns = [s * 10**9 + n - start for _, s, n in found]
    assert 0 < ns[0] <= ns[1] <= ns[2]
    return dict(zip(("entry_ns", "edited_ns", "done_ns"), ns))


def checked_linker(exe, linker):
    comments = command(["readelf", "-p", ".comment", exe]).stdout
    assert (b"Wild " if linker == "wild" else b"LLD ") in comments, comments


def tools(directory, wild):
    linkers = {
        "wild": Path(wild).resolve(),
        "lld": SYSROOT / "lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld",
    }
    versions = {"rust": command([RUSTC, "-vV"]).stdout.decode().strip()}
    for name, path in linkers.items():
        versions[name] = command([path, "--version"]).stdout.decode().strip()
        folder = directory / name
        folder.mkdir(exist_ok=True)
        # argv[0] matters for multicall linkers. Use the canonical executable name.
        import shlex

        wrapper = folder / "ld"
        wrapper.write_text("#!/bin/sh\nexec " + shlex.quote(str(path)) + ' "$@"\n')
        wrapper.chmod(0o700)
    return versions


def body(i):
    ops = []
    for j in range(4):
        ops.append(f"    let x = x.wrapping_add({i * 32 + j + 1});")
        ops.append(f"    let x = x.wrapping_mul({2 * j + 3});")
    return "\n".join(ops) + "\n    x"


def cold_fn(i):
    return f'#[no_mangle]\n#[inline(never)]\npub extern "C" fn jitter_body_cold{i}(x:u64)->u64 {{\n{body(i)}\n}}\n'


def test_sources(size, depth):
    # Stable imported signatures. Only leaf is replaced after each edit.
    sources = {
        "cold" + str(i): "#![no_std]\n" + cold_fn(i) for i in range(size - depth - 2)
    }
    names = ["entry"] + [f"h{i}" for i in range(depth)] + ["leaf"]
    for i, (name, callee) in enumerate(itertools.pairwise(names)):
        if name == "entry":
            code = f"stamp(1); let r=unsafe{{jitter_call_{callee}(x)}}; stamp(3); r"
        else:
            code = f"unsafe{{jitter_call_{callee}(x.wrapping_add({i}))}}"
        sources[name] = (
            "#![no_std]\n"
            + (PROBE if i == 0 else "")
            + f'extern "C" {{fn jitter_call_{callee}(x:u64)->u64;}}\n'
            f'#[no_mangle] pub extern "C" fn jitter_body_{name}(x:u64)->u64{{{code}}}\n'
        )
    return sources, names


def leaf(tag):
    return (
        "#![no_std]\n"
        + PROBE
        + '#[no_mangle] pub extern "C" fn jitter_body_leaf(x:u64)->u64{\n'
        f"    stamp({tag}); x.wrapping_add({tag})\n}}\n"
    )


def cargo_env(work, name, kind):
    return dict(
        os.environ,
        CARGO_INCREMENTAL="1",
        CARGO_PROFILE_TEST_DEBUG="0",
        CARGO_TARGET_DIR=str(work / "targets" / f"{kind}-{name}"),
        RUSTC=RUSTC,
        RUSTC_WRAPPER="",
        CARGO_BUILD_JOBS="4",
        RUSTFLAGS=f"-Awarnings -Clinker-features=-lld -Clink-arg=-B{work / name}",
    )


def unpack_real(work, archive):
    data = (
        Path(archive).read_bytes()
        if archive
        else urllib.request.urlopen(
            f"https://static.crates.io/crates/regex-automata/{REGEX}.crate"
        ).read()
    )
    assert hashlib.sha256(data).hexdigest() == REGEX_HASH
    local = work / "regex.crate"
    local.write_bytes(data)
    with tarfile.open(local) as tf:
        tf.extractall(work, filter="data")
    folder = work / REGEX
    command(
        [CARGO, "fetch", "--locked", "--target", "x86_64-unknown-linux-gnu"], cwd=folder
    )
    return folder


def real_case(work, archive):
    folder = unpack_real(work, archive)
    path = folder / "src/meta/regex.rs"
    src = path.read_text()

    def insert(txt, old, new):
        assert txt.count(old) == 1
        return txt.replace(old, new)

    src = insert(
        src,
        "fn regression_suffix_literal_count() {",
        "fn regression_suffix_literal_count() {\n        stamp(1);",
    )
    src = insert(
        src,
        'assert_eq!(1, re.find_iter("tingling").count());',
        'assert_eq!(1, re.find_iter("tingling").count());\n        stamp(3);',
    )
    src = insert(
        src,
        "pub fn new(pattern: &str) -> Result<Regex, BuildError> {",
        "pub fn new(pattern: &str) -> Result<Regex, BuildError> {\n        stamp(VERSION_ID);",
    )
    src += "\n" + PROBE
    return (
        folder,
        path,
        lambda tag: src.replace("VERSION_ID", str(tag)),
        "meta::regex::tests::regression_suffix_literal_count",
    )


def cargo_case(work, size, depth):
    folder = work / "synthetic"
    (folder / "src").mkdir(parents=True, exist_ok=True)
    (folder / "Cargo.toml").write_text(
        '[package]\nname="jit_synth"\nversion="0.1.0"\nedition="2021"\n'
    )
    count = size - depth - 2
    files = []
    refs = []
    for begin in range(0, count, 125):
        name = f"part{begin}"
        files.append(f"mod {name};")
        ids = range(begin, min(begin + 125, count))
        (folder / f"src/{name}.rs").write_text("".join(cold_fn(i) for i in ids))
        refs.extend(f"{name}::jitter_body_cold{i}" for i in ids)
    helpers = []
    for i in range(depth):
        callee = f"h{i + 1}" if i + 1 < depth else "leaf"
        helpers.append(
            f"#[inline(never)] fn h{i}(x:u64)->u64 {{ {callee}(x.wrapping_add({i + 1})) }}"
        )
    (folder / "src/lib.rs").write_text(
        "\n".join(files + helpers)
        + f"""
{PROBE}
include!("leaf.rs");
static TABLE:[extern "C" fn(u64)->u64; {count}]=[{",".join(refs)}];
#[test] fn entry() {{
    stamp(1);
    std::hint::black_box(&TABLE);
    let value=h0(std::hint::black_box(7));
    assert_eq!(value, std::env::var("EXPECTED").unwrap().parse::<u64>().unwrap());
    stamp(3);
}}
"""
    )
    command([CARGO, "generate-lockfile", "--offline"], cwd=folder)

    def edit(tag):
        return f"#[inline(never)] fn leaf(x:u64)->u64 {{stamp({tag}); x.wrapping_add({tag})}}\n"

    return folder, folder / "src/leaf.rs", edit, "entry"


def cargo_run(work, kind, case, mode, tag, depth, size, verify=False):
    folder, path, edit, test = case
    linker = mode.split("-")[-1]
    env = cargo_env(work, linker, kind)
    env["EXPECTED"] = str(7 + depth * (depth + 1) // 2 + tag)
    contents = edit(tag)
    path.write_text(contents)
    start = now()
    out = command(
        [
            CARGO,
            "test",
            "--locked",
            "--offline",
            "--lib",
            test,
            "--",
            "--exact",
            "--nocapture",
        ],
        env=env,
        cwd=folder,
    )
    finish = now()
    assert b"1 passed" in out.stdout and b"Compiling " in out.stderr, out.stdout
    result = markers(out.stderr, start, tag)
    if verify:
        exe = re.search(rb"Running unittests .*? \((.+)\)", out.stderr)
        assert exe, out.stderr[-800:]
        binary = Path(os.fsdecode(exe[1]))
        checked_linker(binary, linker)
        if kind == "synth":
            check_live(binary, size - depth - 2)
    return dict(**result, exit_ns=finish - start)


def check_live(binary, n):
    symbols = command(["nm", "--defined-only", binary]).stdout
    assert symbols.count(b" jitter_body_cold") == n, (
        n,
        symbols.count(b" jitter_body_cold"),
    )


class Matched:
    def __init__(self, work, size, depth, baseline=None):
        binaries = baseline.resolve() if baseline else ROOT
        work.mkdir(exist_ok=True)
        self.work = work
        self.depth = depth
        self.size = size
        self.path = work / "leaf.rs"
        (work / "hot").mkdir(exist_ok=True)
        (work / "flags.json").write_text(json.dumps(FLAGS))
        sources, names = test_sources(size, depth)
        (work / "manifest.json").write_text(json.dumps(sources))
        self.path.write_text(leaf(101010))
        self.errors = work / "frames"
        self.server = sp.Popen(
            [
                binaries / "target/release/examples/edit_latency",
                binaries / "target/release/jitter",
                RUSTC,
            ],
            stdin=sp.PIPE,
            stdout=sp.PIPE,
            stderr=self.errors.open("wb"),
            cwd=work,
        )
        ready = self.response()
        self.factory_ns = None
        if ready.startswith(b"factory "):
            self.factory_ns = int(ready.split()[1])
            ready = self.response()
        assert ready == b"ready", ready
        self.send("seed")
        assert self.response() == b"seeded"
        self.hot = [f"hot/{name}.o" for name in names]
        self.hotcount = len(names)
        if baseline:
            return
        # Native AOT only re-emits the one changed leaf. Prebuild all other
        # functions and keep every cold body reachable via runtime dispatch.
        count = size - depth - 2
        (work / "cold.rs").write_text(
            "#![no_std]\n" + "".join(cold_fn(i) for i in range(count))
        )
        command([RUSTC, *FLAGS[:-3], "-o", "cold.o", "cold.rs"], cwd=work)
        asm = ".text\n" + "".join(
            f".globl jitter_call_{name}\njitter_call_{name}: jmp jitter_body_{name}\n"
            for name in names[1:]
        )
        (work / "gates.s").write_text(asm + '.section .note.GNU-stack,"",@progbits\n')
        command(["as", "gates.s", "-o", "gates.o"], cwd=work)
        table = ["entry"] + [f"cold{i}" for i in range(count)]
        c = (
            "#include <stdio.h>\n#include <stdlib.h>\ntypedef unsigned long U;\n"
            + "".join(f"extern U jitter_body_{k}(U);\n" for k in table)
            + "U (*table[])(U)={"
            + ",".join(f"jitter_body_{k}" for k in table)
            + "};\n"
            + "int main(int argc,char** argv){unsigned i=argc==2?atoi(argv[1]):0;"
            'if(i>=sizeof(table)/sizeof(table[0]))return 2;printf("%lu\\n",table[i](7));}\n'
        )
        (work / "driver.c").write_text(c)
        command(["gcc", "-c", "-fPIE", "driver.c", "-o", "driver.o"], cwd=work)
        # Validate the actual bytes for the shared mutable partition.
        assert (
            command([RUSTC, *FLAGS], input=self.path.read_bytes(), cwd=work).stdout
            == (work / "hot/leaf.o").read_bytes()
        )

    def response(self):
        line = self.server.stdout.readline()
        if not line:
            raise RuntimeError(self.errors.read_bytes()[-1400:])
        return line.strip()

    def send(self, op):
        self.server.stdin.write((op + "\n").encode())
        self.server.stdin.flush()

    def run(self, mode, tag, verify=False):
        expected = 7 + self.depth * (self.depth + 1) // 2 + tag
        offset = self.errors.stat().st_size
        self.path.write_text(leaf(tag))
        start = now()
        if mode in ("lazy", "prefetch"):
            self.send(mode)
            result = json.loads(self.response())
            end = now()
            assert result["value"] == expected and result["emits"] == 1, result
            assert result["promoted"] == result["private"] == self.hotcount, result
            blob = self.errors.read_bytes()[offset:]
        else:
            linker = mode.split("-")[-1]
            output = self.work / f"app-{linker}"
            obj = command(
                [RUSTC, *FLAGS], input=self.path.read_bytes(), cwd=self.work
            ).stdout
            (self.work / "hot/leaf.o").write_bytes(obj)
            compiled = now()
            command(
                [
                    "gcc",
                    f"-B{self.work / linker}",
                    "-pie",
                    "-Wl,--gc-sections",
                    "driver.o",
                    "cold.o",
                    "gates.o",
                    *self.hot,
                    "-o",
                    output,
                ],
                cwd=self.work,
            )
            linked = now()
            out = command([output, "0"])
            end = now()
            assert int(out.stdout) == expected
            blob = out.stderr
            result = {
                "compile_ns": compiled - start,
                "link_ns": linked - compiled,
                "binary_bytes": output.stat().st_size,
            }
            if verify:
                checked_linker(output, linker)
                check_live(output, self.size - self.depth - 2)
        result.update(markers(blob, start, tag))
        result["exit_ns"] = end - start
        return result

    def close(self):
        self.server.stdin.close()
        self.server.wait(timeout=15)
        assert self.server.returncode == 0


def summary(rows):
    out = {}
    for lane in sorted({r["mode"] for r in rows}):
        samples = [r for r in rows if r["mode"] == lane]
        stats = {}
        for k in samples[0]:
            if not k.endswith("_ns"):
                continue
            v = sorted(t[k] / 1e6 for t in samples)
            stats[k[:-3]] = {
                p: round(x, 3)
                for p, x in [
                    ("median", statistics.median(v)),
                    ("min", min(v)),
                    ("max", max(v)),
                    ("p90", v[(len(v) * 9 - 1) // 10]),
                ]
            }
        out[lane] = stats
    return out


def measure(args):
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    versions = tools(work, args.wild)
    modes = MODES[:]
    cargo = {}
    if not args.only_matched:
        cargo["synth"] = cargo_case(work, args.size, args.depth)
        cargo["regex"] = real_case(work, args.archive)
        modes += CARGOS + ["regex-wild", "regex-lld"]
    print("Preparing fixtures", work, flush=True)
    m = Matched(work, args.size, args.depth)
    previous = None
    rows = []
    try:
        if args.baseline:
            previous = Matched(work / "previous", args.size, args.depth, args.baseline)
            modes += ["previous-lazy", "previous-prefetch"]

        def launch(mode, tag, verify=False):
            if mode.startswith("previous-"):
                return previous.run(mode.removeprefix("previous-"), tag, verify)
            if mode in MODES:
                return m.run(mode, tag, verify)
            kind = "synth" if mode in CARGOS else "regex"
            return cargo_run(
                work, kind, cargo[kind], mode, tag, args.depth, args.size, verify
            )

        for i, mode in enumerate(modes):
            print("Warming", mode, flush=True)
            launch(mode, args.tag + i, True)
            launch(mode, args.tag + 100 + i)
        rng = random.Random(47)
        order = modes.copy()
        rng.shuffle(order)
        for iteration in range(args.trials):
            # Latin rotation balances ordinal position over each complete cycle.
            if iteration and iteration % len(order) == 0:
                rng.shuffle(order)
            order = order[1:] + order[:1]
            for j, mode in enumerate(order):
                tag = args.tag + 1000 + iteration * len(order) + j
                result = launch(mode, tag)
                rows.append(dict(trial=iteration, mode=mode, tag=tag, **result))
            print(
                iteration + 1,
                {r["mode"]: round(r["entry_ns"] / 1e6, 1) for r in rows[-len(order) :]},
                flush=True,
            )
    finally:
        m.close()
        if previous:
            previous.close()
    data = {
        "versions": versions,
        "factory_ns": m.factory_ns,
        "size": args.size,
        "depth": args.depth,
        "trials": args.trials,
        "regex": REGEX if cargo else None,
        "synthetic_rs_lines": sum(
            len(f.read_text().splitlines())
            for f in (work / "synthetic/src").glob("*.rs")
        )
        if cargo
        else None,
        "summary_ms": summary(rows),
        "samples": rows,
    }
    args.output.write_text(json.dumps(data, indent=2) + "\n")
    print("Median ms after save (test entry, edited function, done):")
    for mode, r in data["summary_ms"].items():
        print(mode, [r[k]["median"] for k in ("entry", "edited", "done")])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work",
        type=Path,
        required=True,
        help="Dedicated benchmark directory. Use a fresh one for every size.",
    )
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--archive", type=Path, help="Optional local regex-automata-0.4.13.crate"
    )
    parser.add_argument("--wild", required=True, help="Path to Wild executable")
    parser.add_argument("--size", type=int, default=10000)
    parser.add_argument("--depth", type=int, default=16)
    parser.add_argument("--trials", type=int, default=16)
    parser.add_argument(
        "--tag",
        type=int,
        default=200000,
        help="Use a new base if reusing an existing work directory",
    )
    parser.add_argument(
        "--baseline",
        type=Path,
        help="Interleave a previous Jitter build from this crate root (both release executables required)",
    )
    parser.add_argument("--only-matched", action="store_true")
    args = parser.parse_args()
    assert (
        args.size > args.depth + 2
        and args.depth > 0
        and 0 < args.trials < 10000
        and args.tag > 3
    )
    measure(args)

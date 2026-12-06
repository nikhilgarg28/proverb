"""Compare two-object edits against clean native, mold, and Wild links."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import subprocess
import tempfile
import time


def measure(command):
    start = time.perf_counter_ns()
    subprocess.run(command, check=True)
    return (time.perf_counter_ns() - start) / 1e6


def profile(args, work):
    # Compress the empty BLAKE3 message and write its 32-byte digest to stdout.
    asm = work / "start.s"
    asm.write_text("""
.text
.global _start
_start:
    call marker
    cmp $42,%eax
    jne fail
    lea iv(%rip),%rdi
    lea zeros(%rip),%rsi
    xor %edx,%edx
    xor %ecx,%ecx
    mov $11,%r8d
    sub $64,%rsp
    mov %rsp,%r9
    call blake3_compress_xof_portable
    mov $1,%eax
    mov $1,%edi
    mov %rsp,%rsi
    mov $32,%edx
    syscall
    mov $60,%eax
    xor %edi,%edi
    syscall
fail:
    mov $60,%eax
    mov $1,%edi
    syscall
.section .rodata
.p2align 4
iv: .long 0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
zeros: .zero 64
.section .note.GNU-stack,"",@progbits
""")
    start = work / "start.o"
    obj = work / "portable.o"
    source = Path(args.blake3_c) / "blake3_portable.c"
    subprocess.run(["as", "-o", start, asm], check=True)
    marker_source = work / "marker.s"
    marker_code = '.text\n.global marker\nmarker:\n    mov $42,%eax\n    ret\n.section .note.GNU-stack,"",@progbits\n'
    marker = work / "marker.o"
    edited_marker = work / "edited-marker.o"
    marker_source.write_text(marker_code)
    subprocess.run(["as", "-o", marker, marker_source], check=True)
    marker_source.write_text(marker_code.replace("    mov $42", "    nop\n    mov $42"))
    subprocess.run(["as", "-o", edited_marker, marker_source], check=True)
    subprocess.run(["cc", "-O2", "-fno-asynchronous-unwind-tables",
                    "-fno-stack-protector", "-fno-merge-constants", "-fno-pic",
                    "-ffunction-sections", "-fdata-sections",
                    "-c", source, "-o", obj], check=True)
    modules = [obj]
    if args.module_copies > 1:
        definitions = subprocess.check_output(["nm", "-g", "--defined-only", obj], text=True)
        names = [line.split()[-1] for line in definitions.splitlines()]
        for index in range(1, args.module_copies):
            copy = work / f"portable-{index}.o"
            renames = [f"--redefine-sym={name}={name}_{index}" for name in names]
            subprocess.run(["objcopy", *renames, obj, copy], check=True)
            modules.append(copy)
    competitors = {name: path for name, path in
                   (("mold", args.mold), ("wild", args.wild), ("ld.lld", shutil.which("ld.lld"))) if path}
    baseline = [start, marker, *modules]
    cache = work / "seed-state"
    previous = work / "seed"
    subprocess.run([args.linker, "--cache-dir", cache, "-o", previous, *baseline], check=True)

    # Change two independently linked modules. Both paths still execute the
    # marker and check the published BLAKE3 digest.
    edited_start = work / "edited.o"
    asm.write_text(asm.read_text().replace("call blake3_compress", "nop\n    call blake3_compress"))
    subprocess.run(["as", "-o", edited_start, asm], check=True)
    edited = [edited_start, edited_marker, *modules]
    native = ("proverb-clean", "proverb-audit", "proverb-seed", "proverb-edit", "proverb-noop")
    modes = [*native, *competitors]

    def command(mode, directory):
        if mode in competitors:
            return [competitors[mode], "-static", "-pie", "--no-dynamic-linker", "--no-gc-sections",
                    "--strip-all"], edited
        if mode in ("proverb-edit", "proverb-noop"):
            state = directory / "state"
            # Hard-link the immutable seed files. Candidate links publish new
            # files into this private directory, so samples share no edit state.
            shutil.copytree(cache, state, copy_function=os.link)
            return [args.linker, "--cache-dir", state, "--previous", previous], (
                baseline if mode == "proverb-noop" else edited
            )
        if mode == "proverb-seed":
            return [args.linker, "--cache-dir", directory / "state"], edited
        return [args.linker, *(["--audit"] if mode == "proverb-audit" else [])], edited

    def validate(image):
        digest = subprocess.check_output([image])
        assert digest.hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"

    samples = {name: [] for name in modes}
    launch = {name: [] for name in modes}
    sizes = {}
    order = modes * args.samples
    random.Random(42).shuffle(order)
    for mode in order:
        with tempfile.TemporaryDirectory(dir=work) as directory:
            image = Path(directory) / "image"
            flags, inputs = command(mode, Path(directory))
            samples[mode].append(measure([*flags, "-o", image, *inputs]))
            begin = time.perf_counter_ns()
            validate(image)
            launch[mode].append((time.perf_counter_ns() - begin) / 1e6)
            sizes[mode] = image.stat().st_size

    phases = {}
    publication = {}
    reuse = {}
    for mode in native:
        times = {}
        for _ in range(args.phase_samples):
            with tempfile.TemporaryDirectory(dir=work) as directory:
                image = Path(directory) / "image"
                flags, inputs = command(mode, Path(directory))
                result = subprocess.run([*flags, "--stats", "-o", image, *inputs],
                                        check=True, text=True, capture_output=True)
                for name, ns in re.findall(r"^phase (\w+) (\d+) ns$", result.stderr, re.M):
                    times.setdefault(name, []).append(int(ns) / 1e6)
                cloned, written, size = re.search(r"publication cloned=(true|false) written=(\d+) image=(\d+)",
                                                  result.stderr).groups()
                publication[mode] = {"cloned": cloned == "true", "bytes_written": int(written),
                                     "image_bytes": int(size)}
                match = re.search(r"reused (\d+) of (\d+) objects", result.stderr)
                if match:
                    reuse[mode] = {"reused": int(match[1]), "total": int(match[2])}
                validate(image)
        phases[mode] = {name: statistics.median(rows) for name, rows in times.items()}

    print(json.dumps({"workload": "BLAKE3 portable compression, empty message",
          "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
          "kernel": platform.release(), "cpu_count": len(os.sched_getaffinity(0)),
          "cc": subprocess.check_output(["cc", "--version"], text=True).splitlines()[0],
          "linker_versions": {name: subprocess.check_output([path, "--version"], text=True).splitlines()[0]
                              for name, path in competitors.items()},
          "samples": args.samples, "phase_samples": args.phase_samples,
          "input_objects": len(edited), "edited_objects": 2,
          "input_bytes": sum(path.stat().st_size for path in edited),
          "fresh_link_ms": {k: statistics.median(v) for k, v in samples.items()},
          "exec_to_exit_ms": {k: statistics.median(v) for k, v in launch.items()},
          "executable_bytes": sizes, "phases_ms": phases, "publication": publication,
          "module_reuse": reuse}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker")
    parser.add_argument("blake3_c", help="c directory of the BLAKE3 source distribution")
    parser.add_argument("--samples", type=int, default=31)
    parser.add_argument("--phase-samples", type=int, default=9)
    parser.add_argument("--mold", default=shutil.which("mold"))
    parser.add_argument("--wild", default=shutil.which("wild"))
    parser.add_argument("--module-copies", type=int, default=1,
                        help="replicate the compression object with distinct symbol names")
    args = parser.parse_args()
    if args.module_copies < 1:
        parser.error("--module-copies must be positive")
    if args.samples < 1 or args.phase_samples < 0:
        parser.error("--samples must be positive and --phase-samples must be nonnegative")
    with tempfile.TemporaryDirectory() as directory:
        profile(args, Path(directory))

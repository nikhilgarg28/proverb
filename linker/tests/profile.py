"""Compare fresh output links and run a BLAKE3 known-answer workload on every sample."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import random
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
    subprocess.run(["cc", "-O2", "-fno-asynchronous-unwind-tables",
                    "-fno-stack-protector", "-fno-merge-constants", "-fno-pic",
                    "-c", source, "-o", obj], check=True)
    choices = {"proverb-link": [args.linker], **{
        name: [name, "-static"] for name in ("ld", "ld.lld", "mold") if shutil.which(name)
    }}
    # Seed the warm object's incremental receipts before timing.
    cache = work / "linked-modules"
    previous = work / "seed"
    subprocess.run([args.linker, "--cache-dir", cache, "-o", previous, start, obj], check=True)
    choices["proverb-link-warm"] = [args.linker, "--cache-dir", cache, "--previous", previous]
    samples = {name: [] for name in choices}
    launch = {name: [] for name in choices}
    sizes = {}
    order = list(choices) * args.samples
    random.Random(42).shuffle(order)
    for i, name in enumerate(order):
        image = work / f"generation-{i}"
        samples[name].append(measure([*choices[name], "-o", image, start, obj]))
        begin = time.perf_counter_ns()
        digest = subprocess.check_output([image])
        launch[name].append((time.perf_counter_ns() - begin) / 1e6)
        assert digest.hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        sizes[name] = image.stat().st_size
    print(json.dumps({"workload": "BLAKE3 portable compression, empty message",
          "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
          "kernel": platform.release(), "cpu_count": os.cpu_count(),
          "cc": subprocess.check_output(["cc", "--version"], text=True).splitlines()[0],
          "samples": args.samples, "fresh_link_ms": {k: statistics.median(v) for k,v in samples.items()},
          "exec_to_exit_ms": {k: statistics.median(v) for k,v in launch.items()},
          "executable_bytes": sizes}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker")
    parser.add_argument("blake3_c", help="c directory of the BLAKE3 source distribution")
    parser.add_argument("--samples", type=int, default=31)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        profile(args, Path(directory))

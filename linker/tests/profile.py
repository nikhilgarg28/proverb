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
import sys
import tempfile
import time


def measure(command):
    start = time.perf_counter_ns()
    subprocess.run(command, check=True)
    return (time.perf_counter_ns() - start) / 1e6


def blake3_workload(args, work):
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
    baseline = [start, marker, *modules]
    # Change two independently linked modules. Both paths still execute the
    # marker and check the published BLAKE3 digest.
    edited_start = work / "edited.o"
    asm.write_text(asm.read_text().replace("call blake3_compress", "nop\n    call blake3_compress"))
    subprocess.run(["as", "-o", edited_start, asm], check=True)
    edited = [edited_start, edited_marker, *modules]

    def validate(image, _edited):
        digest = subprocess.check_output([image])
        assert digest.hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"

    return baseline, edited, validate, {
        "workload": "BLAKE3 portable compression, empty message",
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    }


def proverb_workload(args, work):
    scenarios = Path(__file__).resolve().parents[2] / "compiler" / "xtask" / "edit-scenarios"
    sys.path.insert(0, str(scenarios))
    from gen import generate, module_text

    modules = args.module_copies
    functions = 16
    generate(work, modules, functions)
    start = work / "start.o"
    subprocess.run(["as", "-o", start, "-"], check=True, text=True, input="""
.text
.global _start
_start:
    call main
    mov %eax, %edi
    mov $231, %eax
    syscall
.section .note.GNU-stack,"",@progbits
""")

    def compile_objects(expected_status):
        image = work / "compiled"
        subprocess.run([args.proverb, "build", "--backend", "cranelift", "--dev-linker", "system",
                        "-o", image], cwd=work, check=True, stdout=sys.stderr)
        assert subprocess.run([image]).returncode == expected_status
        return set(work.glob("target/proverb-cache/native-v1/*/module-objects/*.o"))

    def by_module(paths):
        identity = work / "module-id"
        unused_object = work / "copy.o"
        objects = {}
        for path in paths:
            subprocess.run(["objcopy", "--dump-section", f".proverb.module.v1={identity}",
                            path, unused_object], check=True)
            key = identity.read_bytes()
            assert len(key) == 32 and key not in objects
            objects[key] = path
        return objects

    before = compile_objects(1)
    objects = by_module(before)
    assert len(objects) == modules + 1
    baseline = [start, *(objects[key] for key in sorted(objects))]
    for module in (modules - 2, modules - 1):
        (work / f"src/m{module}.prvb").write_text(module_text(module, functions, seed=9))
    edited_modules = by_module(compile_objects(7) - before)
    assert len(edited_modules) == 2 and edited_modules.keys() <= objects.keys()
    objects.update(edited_modules)
    edited = [start, *(objects[key] for key in sorted(objects))]

    def validate(image, edited):
        assert subprocess.run([image]).returncode == (7 if edited else 1)

    return baseline, edited, validate, {
        "workload": "Proverb modules compiled with Cranelift",
        "source_modules": modules,
        "functions_per_module": functions,
    }


def apple_workload(args, work):
    src = work / "src"
    src.mkdir()
    (work / "Proverb.toml").write_text('[package]\nname = "apple_link_profile"\n')
    modules, functions = args.module_copies, 16

    def write_module(index, value):
        (src / f"m{index}.prvb").write_text("".join(
            f"pub fn f{item}() -> u32 {{ {value if item == 0 else 7}u32 }}\n"
            for item in range(functions)))

    for index in range(modules):
        write_module(index, 7)
    helpers = "".join(f"fn check{index}() -> bool {{ " + " && ".join(
        f"m{index}::f{item}() == 7u32" for item in range(functions)) + " }\n"
        for index in range(modules))
    checks = " && ".join(f"check{index}()" for index in range(modules))
    (src / "main.prvb").write_text(
        "".join(f"mod m{index};\n" for index in range(modules)) + helpers
        + f"fn main() -> u32 {{ if {checks} {{ 1u32 }} else {{ 7u32 }} }}\n")
    capture = work / "link-arguments.json"
    wrapped = work / "capture-link-inputs"
    linker = str(Path(args.linker).resolve())
    wrapped.write_text(f"""#!/usr/bin/env python3
import json, os, sys
from pathlib import Path
Path({str(capture)!r}).write_text(json.dumps(sys.argv[1:]))
os.execv({linker!r}, [{linker!r}, *sys.argv[1:]])
""")
    wrapped.chmod(0o700)
    env = dict(os.environ, PROVERB_LINK=str(wrapped))
    env.pop("MACOSX_DEPLOYMENT_TARGET", None)

    def validate(image, edited):
        assert subprocess.run([image]).returncode == (7 if edited else 1)

    def objects(edited):
        image = work / "compiled"
        report = work / "timings.json"
        subprocess.run([args.proverb, "build", "--backend", "cranelift", "--dev-linker", "auto",
                        "--timings-json", report, "-o", image], cwd=work, env=env, check=True,
                       stdout=sys.stderr)
        link, = (s for s in json.loads(report.read_text())["stages"] if s["stage"] == "dev-link")
        assert link["linker"] == "proverb", link
        validate(image, edited)
        argv = json.loads(capture.read_text())
        assert "--content-addressed" in argv, argv
        return [Path(arg) for arg in argv if arg.endswith(".o")]

    baseline = objects(False)
    write_module(modules - 1, 9)
    write_module(modules - 2, 9)
    edited = objects(True)
    assert len(baseline) == len(edited) == modules + 1
    assert sum(old != new for old, new in zip(baseline, edited)) == 2
    return baseline, edited, validate, {
        "workload": "Proverb modules compiled with Cranelift on Apple Silicon",
        "source_modules": modules,
        "functions_per_module": functions,
    }


def profile(args, work):
    make_workload = apple_workload if args.apple else proverb_workload if args.proverb else blake3_workload
    baseline, edited, validate, workload = make_workload(args, work)
    native_flags = ["--entry", "_main"] if args.apple else []
    cache_flags = [*native_flags, "--content-addressed"] if args.apple else []
    cached_baseline, cached_edited = baseline, edited
    if args.b3sum:
        blobs = work / "object-blobs"
        blobs.mkdir()
        addressed = {}
        for path in dict.fromkeys([*baseline, *edited]):
            digest = subprocess.check_output([args.b3sum, path], text=True).split()[0]
            assert re.fullmatch(r"[a-f0-9]{64}", digest)
            blob = blobs / f"{digest}.o"
            if not blob.exists():
                os.link(path, blob)
            addressed[path] = blob
        cache_flags = ["--content-addressed"]
        cached_baseline = [addressed[path] for path in baseline]
        cached_edited = [addressed[path] for path in edited]
    competitors = {name: path for name, path in
                   (("mold", args.mold), ("wild", args.wild), ("ld.lld", shutil.which("ld.lld"))) if path}
    if args.apple:
        apple_linker = subprocess.check_output(["xcrun", "--find", "ld"], text=True).strip()
        sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
        sdk_version = subprocess.check_output(["xcrun", "--show-sdk-version"], text=True).strip()
        competitors = {"apple-ld": apple_linker}
    cache = work / "seed-state"
    previous = work / "seed"
    subprocess.run([args.linker, *cache_flags, "--cache-dir", cache, "-o", previous,
                    *cached_baseline], check=True)
    # The full audit must agree before measuring a faster edit of this generation.
    with tempfile.TemporaryDirectory(dir=work) as directory:
        trial = Path(directory)
        outputs = []
        for mode in ([], ["--audit"]):
            state = trial / f"state-{len(outputs)}"
            image = trial / f"image-{len(outputs)}"
            shutil.copytree(cache, state, copy_function=os.link)
            subprocess.run([args.linker, *mode, *cache_flags, "--cache-dir", state,
                            "--previous", previous, "-o", image, *cached_edited], check=True)
            validate(image, True)
            outputs.append(image.read_bytes())
        assert outputs[0] == outputs[1], "edited link disagrees with the full audit"
    reference_cache = work / "reference-state"
    reference = work / "reference-seed"
    if args.reference_linker:
        subprocess.run([args.reference_linker, *cache_flags, "--cache-dir", reference_cache,
                        "-o", reference, *cached_baseline], check=True)
    native = ("proverb-clean", "proverb-audit", "proverb-seed", "proverb-edit", "proverb-noop")
    if args.reference_linker:
        native += ("reference-clean", "reference-seed", "reference-edit")
    modes = [*native, *competitors]

    def command(mode, directory):
        if mode == "apple-ld":
            return [apple_linker, "-arch", "arm64", "-platform_version", "macos", "11.0", sdk_version,
                    "-syslibroot", sdk, "-e", "_main", "-lSystem"], edited
        if mode in competitors:
            return [competitors[mode], "-static", "-pie", "--no-dynamic-linker", "--no-gc-sections",
                    "--strip-all"], edited
        if mode in ("proverb-edit", "proverb-noop", "reference-edit"):
            state = directory / "state"
            reference_run = mode == "reference-edit"
            # Hard-link the immutable seed files. Candidate links publish new
            # files into this private directory, so samples share no edit state.
            shutil.copytree(reference_cache if reference_run else cache, state, copy_function=os.link)
            return [args.reference_linker if reference_run else args.linker, *cache_flags, "--cache-dir", state,
                    "--previous", reference if reference_run else previous], (
                cached_baseline if mode == "proverb-noop" else cached_edited
            )
        if mode in ("proverb-seed", "reference-seed"):
            executable = args.linker if mode == "proverb-seed" else args.reference_linker
            return [executable, *cache_flags, "--cache-dir", directory / "state"], cached_edited
        if mode == "reference-clean":
            return [args.reference_linker, *native_flags], edited
        return [args.linker, *native_flags, *(["--audit"] if mode == "proverb-audit" else [])], edited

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
            validate(image, mode != "proverb-noop")
            launch[mode].append((time.perf_counter_ns() - begin) / 1e6)
            sizes[mode] = image.stat().st_size

    phases = {}
    publication = {}
    reuse = {}
    overlay = {}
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
                match = re.search(r"patched (\d+) of (\d+) (?:Mach-O )?objects in audited image", result.stderr)
                if match:
                    overlay[mode] = {"patched": int(match[1]), "total": int(match[2])}
                validate(image, mode != "proverb-noop")
        phases[mode] = {name: statistics.median(rows) for name, rows in times.items()}

    if args.wild_phases and "wild" in competitors:
        times = {}
        for _ in range(args.phase_samples):
            with tempfile.TemporaryDirectory(dir=work) as directory:
                image = Path(directory) / "image"
                flags, inputs = command("wild", Path(directory))
                result = subprocess.run([*flags, "--time", "-o", image, *inputs],
                                        check=True, text=True, capture_output=True)
                timing = result.stdout + "\n" + result.stderr
                for ms, name in re.findall(r"^[^\d\n]+(\d+\.\d+) (.+)$", timing, re.M):
                    times.setdefault(name, []).append(float(ms))
                validate(image, True)
        phases["wild"] = {name: statistics.median(rows) for name, rows in times.items()}

    link_ms = {name: statistics.median(rows) for name, rows in samples.items()}
    clean_paths = ["proverb-clean", *competitors]
    fastest = min(clean_paths, key=link_ms.__getitem__)
    baseline_ms = link_ms[fastest]
    target_speedup = 2
    speedup = baseline_ms / link_ms["proverb-edit"]
    qualification = {"fastest_clean": fastest, "target_speedup": target_speedup,
                     "target_ms": baseline_ms / target_speedup, "speedup": speedup,
                     "both_modern_linkers_measured": {"mold", "wild"} <= competitors.keys(),
                     "meets_target": speedup >= target_speedup}
    wild_qualification = None
    if "wild" in link_ms:
        wild = link_ms["wild"]
        wild_qualification = {"clean_target_ms": wild, "edit_target_ms": wild / 2,
                              "clean_meets_target": link_ms["proverb-clean"] <= wild,
                              "edit_meets_target": link_ms["proverb-edit"] <= wild / 2}
    apple_speedup = None
    if "apple-ld" in link_ms:
        apple_speedup = {mode.removeprefix("proverb-"): link_ms["apple-ld"] / link_ms[mode]
                        for mode in ("proverb-clean", "proverb-seed", "proverb-edit", "proverb-noop")}
    print(json.dumps({**workload,
          "kernel": platform.release(),
          "cpu_count": len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count(),
          "cc": subprocess.check_output(["cc", "--version"], text=True).splitlines()[0],
          "linker_versions": {name: subprocess.run(
              [path, "-v" if name == "apple-ld" else "--version"], stdout=subprocess.PIPE,
              stderr=subprocess.STDOUT, text=True, check=name != "apple-ld"
          ).stdout.splitlines()[0] for name, path in competitors.items()},
          "samples": args.samples, "phase_samples": args.phase_samples,
          "input_objects": len(edited), "edited_objects": 2, "content_addressed": bool(cache_flags),
          "input_bytes": sum(path.stat().st_size for path in edited),
          "fresh_link_ms": link_ms, "qualification": qualification,
          "wild_qualification": wild_qualification,
          "speedup_vs_apple_ld": apple_speedup,
          "exec_to_exit_ms": {k: statistics.median(v) for k, v in launch.items()},
          "executable_bytes": sizes, "phases_ms": phases, "publication": publication,
          "module_reuse": reuse, "overlay_replay": overlay}, indent=2))
    return qualification, wild_qualification


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker")
    parser.add_argument("blake3_c", nargs="?", help="c directory of the BLAKE3 source distribution")
    parser.add_argument("--proverb", type=lambda path: Path(path).resolve(),
                        help="compile a Proverb fixture instead of using BLAKE3")
    parser.add_argument("--samples", type=int, default=31)
    parser.add_argument("--phase-samples", type=int, default=9)
    parser.add_argument("--mold", default=shutil.which("mold"))
    parser.add_argument("--wild", default=shutil.which("wild"))
    parser.add_argument("--wild-phases", action="store_true",
                        help="record Wild's nested --time phases separately from wall timings")
    parser.add_argument("--b3sum", help="use this tool to name cached input paths by BLAKE3 digest")
    parser.add_argument("--reference-linker", help="interleave a prior Proverb linker on clean and edited inputs")
    parser.add_argument("--require-2x", action="store_true",
                        help="fail unless both modern linkers were measured and the edit meets the 2x target")
    parser.add_argument("--require-wild-parity", action="store_true",
                        help="require clean parity and 2x faster edited links against Wild")
    parser.add_argument("--module-copies", type=int,
                        help="number of Proverb modules or copies of the compression object")
    args = parser.parse_args()
    args.apple = (platform.system(), platform.machine()) == ("Darwin", "arm64")
    if args.apple and (not args.proverb or args.b3sum):
        parser.error("Apple Silicon profiling needs --proverb and uses the compiler's cached object digests")
    if bool(args.blake3_c) == bool(args.proverb):
        parser.error("provide either blake3_c or --proverb")
    if args.module_copies is None:
        args.module_copies = 96 if args.proverb else 1
    if args.module_copies < (2 if args.proverb else 1):
        parser.error("--module-copies must be at least 2 for Proverb or 1 for BLAKE3")
    if args.samples < 1 or args.phase_samples < 0:
        parser.error("--samples must be positive and --phase-samples must be nonnegative")
    with tempfile.TemporaryDirectory() as directory:
        qualification, wild_qualification = profile(args, Path(directory))
    if args.require_2x and not (qualification["both_modern_linkers_measured"] and qualification["meets_target"]):
        raise SystemExit("edited link did not qualify for the 2x speedup target")
    if args.require_wild_parity and not (wild_qualification and wild_qualification["clean_meets_target"]
                                        and wild_qualification["edit_meets_target"]):
        raise SystemExit("links did not qualify for clean parity and 2x edited speedup against Wild")

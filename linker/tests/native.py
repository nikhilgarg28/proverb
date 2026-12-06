"""Exercise the installed Proverb compiler and both static link paths on Linux x86-64."""
import json
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import struct
import signal
import time
import tempfile


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def check(compiler, linker, work):
    source = work / "answer.prvb"
    source.write_text("pub extern fn answer() -> u32 { 42u32 }\n")
    obj = work / "answer.o"
    run(compiler, "build", "--backend", "cranelift", "--emit", "obj", source, "-o", obj)
    start = work / "entry.s"
    start.write_text("""
.text
.globl _start
_start:
    call answer
    mov %eax, %edi
    mov $60, %eax
    syscall
.section .note.GNU-stack,"",@progbits
""")
    entry = work / "entry.o"
    run("as", "-o", entry, start)
    image = work / "image"
    baseline = work / "reference"
    run("ld", "-static", "-o", baseline, entry, obj)
    run(linker, "--audit", "-o", image, entry, obj)
    assert subprocess.run([baseline]).returncode == 42
    assert subprocess.run([image]).returncode == 42
    run(linker, "--check-image", image, entry, obj)
    # Change the relocation on the entry's call without changing its opcode.
    damaged = bytearray(image.read_bytes())
    entry_va = struct.unpack_from("<Q", damaged, 24)[0]
    for ph in range(64, 64 + 56 * struct.unpack_from("<H", damaged, 56)[0], 56):
        kind, flags, offset, address, _, size = struct.unpack_from("<IIQQQQ", damaged, ph)
        if kind == 1 and flags & 1 and address <= entry_va < address + size:
            site = offset + entry_va - address
            assert damaged[site] == 0xe8
            damaged[site + 1] ^= 1
            break
    else:
        raise AssertionError("entry has no executable mapping")
    corrupt = work / "corrupt"
    corrupt.write_bytes(damaged)
    rejected = subprocess.run([linker, "--check-image", corrupt, entry, obj], capture_output=True)
    assert rejected.returncode and b"relocation disagrees" in rejected.stderr, rejected.stderr
    # A second mapping can bypass the intended permissions even when all
    # relocated fields still have the expected bytes.
    for name, change, message in [
        ("entry", lambda b: struct.pack_into("<Q", b, 24, entry_va + 1), b"entry address mismatch"),
        ("executable-stack", lambda b: struct.pack_into("<I", b, 64 + 56 * (struct.unpack_from("<H", b, 56)[0] - 1) + 4, 7), b"stack permissions"),
        ("header-padding", lambda b: b.__setitem__(4095, 1), b"padding"),
        ("section-header", lambda b: b.__setitem__(50, 1), b"header fields"),
        ("writable-text", lambda b: struct.pack_into("<I", b, ph + 4, 7), b"permissions"),
        ("header-alias", lambda b: struct.pack_into("<Q", b, ph + 16, 0), b"overlapping"),
    ]:
        mutated = bytearray(image.read_bytes())
        change(mutated)
        candidate = work / name
        candidate.write_bytes(mutated)
        result = subprocess.run([linker, "--check-image", candidate, entry, obj], capture_output=True)
        assert result.returncode and message in result.stderr, result.stderr
    expected = image.read_bytes()
    run(linker, "--audit", "-o", image, entry, obj)
    assert image.read_bytes() == expected

    cache = work / "linked-objects"
    warm = [linker, "--audit", "--cache-dir", cache, "--stats", "--previous", image, "-o", image, entry, obj]
    assert b"reused 0 of 2" in run(*warm, capture_output=True).stderr
    assert b"reused 2 of 2" in run(*warm, capture_output=True).stderr
    assert image.read_bytes() == expected
    # The warm hit uses a single index and the previous executable. Damage to
    # that index rebuilds the module bytes without discarding valid placement.
    extents, = cache.glob("module-extents-v2-*")
    assert not any(len(path.name) == 64 for path in cache.iterdir())
    extents.write_bytes(b"damaged module extent index")
    assert b"reused 0 of 2" in run(*warm, capture_output=True).stderr
    assert image.read_bytes() == expected
    assert b"reused 2 of 2" in run(*warm, capture_output=True).stderr
    exact = [arg for arg in warm if arg != "--audit"]
    assert b"reused audited executable" in run(*exact, capture_output=True).stderr
    other_linker = work / "other-linker"
    shutil.copy2(linker, other_linker)
    with other_linker.open("ab") as file:
        file.write(b"\nlinker revision fixture\n")
    replaced = run(other_linker, *exact[1:], capture_output=True)
    assert b"reused audited executable" not in replaced.stderr, replaced.stderr
    assert b"reused 0 of 2 objects" in replaced.stderr, replaced.stderr
    assert image.read_bytes() == expected
    damaged = bytearray(expected)
    damaged[-1] ^= 1
    image.write_bytes(damaged)
    assert b"reused audited executable" not in run(*exact, capture_output=True).stderr
    assert image.read_bytes() == expected
    # A different entry must be resolved, even with identical object bytes.
    missing_entry = subprocess.run([*exact, "--entry", "absent"], capture_output=True)
    assert missing_entry.returncode and b"missing entry" in missing_entry.stderr
    assert image.read_bytes() == expected
    for receipt in cache.iterdir():
        receipt.write_bytes(b"damaged")
    assert b"reused 0 of 2" in run(*warm, capture_output=True).stderr

    # An output directory can disappear between builds (test harnesses use
    # fresh ones). A valid receipt can restore the exact audited image.
    image.unlink()
    run(*warm, capture_output=True)  # seed the clean (no-base) history
    image.unlink()
    restored = run(*exact, capture_output=True)
    assert b"reused audited executable" in restored.stderr
    assert image.read_bytes() == expected
    saved, = cache.glob("generation-*")
    # Mutating the published inode must never mutate the generation store.
    image.write_bytes(b"modified public output")
    assert saved.read_bytes() == expected
    image.unlink()
    saved.write_bytes(b"damaged generation")
    rebuilt = run(*exact, capture_output=True)
    assert b"reused audited executable" not in rebuilt.stderr
    assert saved.read_bytes() == image.read_bytes() == expected

    # Keep answer's layout fixed but change its code. The unchanged caller
    # should hit and the image should equal the uncached result byte-for-byte.
    source.write_text("pub extern fn answer() -> u32 { 43u32 }\n")
    run(compiler, "build", "--backend", "cranelift", "--emit", "obj", source, "-o", obj)
    assert b"reused 1 of 2" in run(*warm, capture_output=True).stderr
    run(linker, "--audit", "-o", baseline, entry, obj)
    assert image.read_bytes() == baseline.read_bytes()
    assert subprocess.run([image]).returncode == 43
    expected = image.read_bytes()

    # A failed candidate must preserve the previous runnable image.
    missing = subprocess.run([linker, "-o", image, entry], capture_output=True)
    assert missing.returncode and b"unresolved symbol" in missing.stderr
    assert image.read_bytes() == expected

    # This allocatable custom section has semantics outside the native subset.
    extra = work / "extra.s"
    extra.write_text('.section custom,"a"\n.byte 42\n.section .note.GNU-stack,"",@progbits\n')
    other = work / "extra.o"
    run("as", "-o", other, extra)
    fallback = run(linker, "--fallback", "ld", "-o", image, entry, obj, other, capture_output=True)
    assert b"system link" in fallback.stderr
    assert subprocess.run([image]).returncode == 43

    # Exercise the real build driver, including its ordinary hosted fallback.
    package = work / "demo"
    (package / "src").mkdir(parents=True)
    manifest = package / "Proverb.toml"
    manifest.write_text('[package]\nname = "demo"\n')
    main = package / "src/main.prvb"
    main.write_text("fn main() -> u32 { 42u32 }\n")
    build = [compiler, "build", "--manifest-path", manifest, "--bin", "demo",
             "--dev-linker", "auto", "-o", image]
    times = work / "link-times.json"
    build.extend(["--timings-json", times])
    result = run(*build, env=dict(os.environ, PROVERB_LINK=linker), capture_output=True)
    stage = next(s for s in json.loads(times.read_text())["stages"] if s["stage"] == "dev-link")
    assert stage["linker"] == "proverb" and stage["fallback_reason"] is None, stage
    assert b"fallback" not in result.stderr, result.stderr
    assert subprocess.run([image]).returncode == 42
    assert b"INTERP" not in subprocess.check_output(["readelf", "-l", image])
    result = run(*build, env=dict(os.environ, PROVERB_LINK=str(work / "absent")), capture_output=True)
    stage = next(s for s in json.loads(times.read_text())["stages"] if s["stage"] == "dev-link")
    assert stage["linker"] == "system" and "unavailable" in stage["fallback_reason"], stage
    assert b"fallback" in result.stderr
    assert subprocess.run([image]).returncode == 42


def compiler_executable_abort(compiler, linker, work):
    import resource
    import signal

    root = work / "executable-abort"
    (root / "src").mkdir(parents=True)
    manifest = root / "Proverb.toml"
    manifest.write_text('[package]\nname = "fatal"\n')
    main = root / "src/main.prvb"
    image = root / "image"
    times = root / "timings.json"

    def inherited_abort_mask():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        signal.signal(signal.SIGABRT, signal.SIG_IGN)
        signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGABRT})

    def fatal_result():
        result = subprocess.run([image], capture_output=True, preexec_fn=inherited_abort_mask)
        assert result.returncode == -signal.SIGABRT, result
        return result.stderr

    for body in ("abort!()", "assert(false)"):
        main.write_text(f"fn main() {{ {body}; }}")
        for selection, policy, tool, chosen in (
            (["--manifest-path", manifest], "system", linker, None),
            (["--manifest-path", manifest], "auto", linker, "proverb"),
            (["--manifest-path", manifest], "auto", root / "missing-linker", "system"),
            ([main], "auto", linker, "proverb"),
        ):
            run(compiler, "build", *selection, "--dev-linker", policy,
                "--timings-json", times, "-o", image,
                env=dict(os.environ, PROVERB_LINK=str(tool)), capture_output=True)
            stages = json.loads(times.read_text())["stages"]
            attempt = next((stage for stage in stages if stage["stage"] == "dev-link"), None)
            assert (attempt and attempt["linker"]) == chosen, stages
            message = fatal_result()
            assert message == (b"proverb: explicit abort\n" if body == "abort!()"
                               else b"proverb: assertion failed\n"), message


def forced_move(linker, work):
    # Block the first generation in read(0) until the second has been published.
    entry = work / "wait.s"
    entry.write_text("""
.text
.globl _start
_start:
    sub $16,%rsp
    xor %eax,%eax
    xor %edi,%edi
    mov %rsp,%rsi
    mov $1,%edx
    syscall
    call pv_dev_61
    mov %eax,%edi
    mov $60,%eax
    syscall
.section .note.GNU-stack,"",@progbits
""")
    caller = work / "wait.o"
    mod = work / "callee.o"
    src = work / "callee.s"
    run("as", "-o", caller, entry)
    output = work / "live"
    cache = work / "move-cache"
    def build(padding, value):
        src.write_text(f"""
.text
{f".space {padding},0x90" if padding else ""}
.globl pv_dev_61
.hidden pv_dev_61
.type pv_dev_61,@function
pv_dev_61:
    mov ${value},%eax
    ret
.section .note.GNU-stack,"",@progbits
""")
        run("as", "-o", mod, src)
        return run(linker, "--audit", "--stats", "--cache-dir", cache, "--previous", output,
                   "-o", output, caller, mod, capture_output=True)
    build(0, 41)
    with subprocess.Popen([output], stdin=subprocess.PIPE) as old:
        rebuilt = build(8192, 43)
        assert b"reused 1 of 2" in rebuilt.stderr, rebuilt.stderr
        assert subprocess.run([output], input=b"x").returncode == 43
        old.communicate(input=b"x", timeout=5)
        assert old.returncode == 41


def nested_function_identity(compiler, linker, work):
    original = """fn main() -> u32 {
        fn helper() -> u32 { fn leaf() -> u32 { 9u32 } leaf() }
        let first = { fn pick() -> u32 { 1u32 } pick() };
        let second = { fn pick() -> u32 { 2u32 } pick() };
        if first == 1u32 { if second == 2u32 { helper() } else { 0u32 } } else { 0u32 }
    }"""
    for variant in ("original", "shifted", "warm-edit"):
        root = work / ("nested-original" if variant == "warm-edit" else f"nested-{variant}")
        (root / "src").mkdir(parents=True, exist_ok=True)
        manifest = root / "Proverb.toml"
        manifest.write_text('[package]\nname="locals"\n')
        source = original
        if variant != "original":
            source = "fn before() {}\n" + source.replace("fn leaf()", "fn unrelated() {} fn leaf()")
        (root / "src/main.prvb").write_text(source)
        image = root / "image"
        run(compiler, "build", "--dev-linker", "auto", "--verify-incremental", "--manifest-path",
            manifest, "-o", image, env=dict(os.environ, PROVERB_LINK=linker))
        assert subprocess.run([image]).returncode == 9
        names = set()
        for obj in root.glob("target/proverb-cache/native-v1/*/module-objects/*.o"):
            lines = subprocess.check_output(["nm", "--defined-only", obj], text=True).splitlines()
            names.update(bytes.fromhex(line.split()[-1][7:]).decode()
                         for line in lines if " T pv_dev_" in line)
        assert {"main::$local::helper#0", "main::$local::helper#0::$local::leaf#0",
                "main::$local::pick#0", "main::$local::pick#1"} <= names, names


def insert_dependency(compiler, linker, work):
    directory = work / "dependency-identity"
    for name in ("app", "alpha", "zeta"):
        (directory / name / "src").mkdir(parents=True)
    for name, function, code in [("alpha", "marker", 1), ("zeta", "id", 9)]:
        (directory / name / "Proverb.toml").write_text('[package]\nname="library"\n')
        (directory / name / "src/lib.prvb").write_text(f"pub fn {function}() -> u32 {{ {code}u32 }}")
    root = directory / "app"
    def build(extra):
        manifest = '[package]\nname="app"\n[dependencies]\nzz={path="../zeta"}\n'
        body = "zz::id()"
        if extra:
            manifest += 'aa={path="../alpha"}\n'
            body = "if aa::marker() == 1u32 { zz::id() } else { 0u32 }"
        (root / "Proverb.toml").write_text(manifest)
        (root / "src/main.prvb").write_text("fn main() -> u32 { " + body + " }")
        image = root / "image"
        run(compiler, "build", "--manifest-path", root / "Proverb.toml", "--dev-linker", "auto",
            "-o", image, env=dict(os.environ, PROVERB_LINK=linker))
        assert subprocess.run([image]).returncode == 9
        definitions = []
        for obj in root.glob("target/proverb-cache/native-v1/*/module-objects/*.o"):
            symbols = subprocess.check_output(["nm", "--defined-only", obj], text=True).splitlines()
            definitions.extend(bytes.fromhex(s.split()[-1][7:]).decode()
                               for s in symbols if " T pv_dev_" in s)
        return {name for name in definitions if name.endswith("::id")}
    prior = build(False)
    assert len(prior) == 1
    # Retained cache namespaces also contain earlier objects. Requiring exactly
    # the prior set detects any renamed copy in the newly generated objects.
    assert build(True) == prior
    cache, = root.glob("target/proverb-cache/linked-v1/*")
    assert len(list(cache.glob("generation-*"))) == 2


def compiler_import_index(compiler, linker, work):
    root = work / "index"
    (root / "src").mkdir(parents=True)
    manifest = root / "Proverb.toml"
    manifest.write_text('[package]\nname="indexed"\n')
    (root / "src/main.prvb").write_text("mod sibling; fn main() -> u32 { sibling::value() }")
    # Keep an independent text section large enough to reference from the
    # previous image after changing just the entry's callee.
    stable = "pub fn stable(x: u32) -> u32 { " + " else ".join(
        f"if x == {i}u32 {{ {i + 3}u32 }}" for i in range(8)) + " else { x } }\n"
    (root / "src/sibling.prvb").write_text(stable + "pub fn value() -> u32 { 23u32 }")
    run(compiler, "build", "--manifest-path", manifest, "--dev-linker", "auto", "-o", root / "system",
        env=dict(os.environ, PROVERB_LINK=str(root / "missing-linker")))
    assert subprocess.run([root / "system"]).returncode == 23
    objects = sorted(root.glob("target/proverb-cache/native-v1/*/module-objects/*.o"))
    stripped = []
    imports = {}
    for i, obj in enumerate(objects):
        metadata = root / f"index-{i}"
        plain = root / f"plain-{i}.o"
        run("objcopy", "--dump-section", f".proverb.imports.v1={metadata}", obj, root / "dump.o")
        imports[obj] = metadata.read_bytes()
        run("objcopy", "--remove-section", ".proverb.imports.v1", obj, plain)
        stripped.append(plain)
    target = b"pv_dev_" + b"indexed::sibling::value".hex().encode()
    assert any(target in data.split(b"\0") for data in imports.values()), imports
    common = [linker, "--proverb-main", "--audit", "--cache-dir", root / "cache"]
    base = root / "base"
    run(*common, "-o", base, *objects)
    cold = root / "cold"
    run(linker, "--proverb-main", "--audit", "-o", cold, *objects)
    assert cold.read_bytes() == base.read_bytes()
    # A request by digest can run a previously audited image with a backing
    # blob offline. A stale generation must fetch and validate the inputs.
    replay = root / "replay"
    by_digest = [linker, "--proverb-main", "--content-addressed", "--cache-dir", root / "cache",
                 "--stats", "--previous", base, "-o", replay, *objects]
    offline = objects[0].with_suffix(".offline")
    objects[0].rename(offline)
    try:
        result = run(*by_digest, capture_output=True)
        assert b"object inputs read: 0" in result.stderr
        assert replay.read_bytes() == base.read_bytes()
        assert subprocess.run([replay]).returncode == 23
        stale = root / "stale"
        stale.write_bytes(b"invalid generation")
        with_stale = [stale if arg == base else arg for arg in by_digest]
        assert subprocess.run(with_stale, capture_output=True).returncode
        objects[0].write_bytes(b"stale object bytes")
        rejected = subprocess.run(with_stale, capture_output=True)
        assert rejected.returncode and b"disagree with requested digest" in rejected.stderr
        assert replay.read_bytes() == base.read_bytes()
    finally:
        offline.replace(objects[0])
    run(*with_stale, capture_output=True)
    assert replay.read_bytes() == base.read_bytes()
    images = []
    for i, inputs in enumerate([objects, stripped]):
        out = root / f"image-{i}"
        run(*common, "--previous", base, "-o", out, *inputs)
        assert subprocess.run([out]).returncode == 23
        images.append(out.read_bytes())
    assert images[0] == images[1]
    # An extra import resolving successfully must still fail the independent audit.
    provider = next(obj for obj, data in imports.items() if not data)
    fake = root / "fake"
    fake.write_bytes(b"_start\0")
    damaged = root / "damaged.o"
    run("objcopy", "--update-section", f".proverb.imports.v1={fake}", provider, damaged)
    result = subprocess.run([*common, "-o", base,
                             *(damaged if obj == provider else obj for obj in objects)],
                            capture_output=True)
    assert result.returncode and b"index disagrees" in result.stderr, result.stderr
    assert base.read_bytes() == images[0]
    importer = next(obj for obj, data in imports.items() if target in data.split(b"\0"))
    fake.write_bytes(b"")
    run("objcopy", "--update-section", f".proverb.imports.v1={fake}", importer, damaged)
    result = subprocess.run([linker, "--proverb-main", "-o", base,
                             *(damaged if obj == importer else obj for obj in objects)],
                            capture_output=True)
    assert result.returncode and b"canonical reference lacks a stub" in result.stderr, result.stderr
    assert base.read_bytes() == images[0]

    generation = next((root / "cache").glob("placement-v4-*")).name.removeprefix("placement-v4-")
    metrics = root / "timings"
    destination = root / "driver-image"
    driver = [compiler, "build", "--dev-linker", "auto", "--verify-incremental", "--manifest-path",
              manifest, "--timings-json", metrics, "-o", destination]
    env = dict(os.environ, PROVERB_LINK=linker)
    run(*driver, env=env)
    driver_base = root / "driver-base"
    driver_base.write_bytes(destination.read_bytes())
    (root / "src/sibling.prvb").write_text(stable + "pub fn value() -> u32 { 29u32 }")
    # A second driver inode has a different local tool identity. It still
    # finds the predecessor's section index for the same target graph.
    copied_driver = root / "other-proverb"
    shutil.copy2(compiler, copied_driver)
    with copied_driver.open("ab") as file:
        file.write(b"\ndriver revision fixture\n")
    driver[0] = copied_driver
    run(*driver, env=env)
    event = next(s for s in json.loads(metrics.read_text())["stages"] if s["stage"] == "dev-link")
    assert event["linker"] == "proverb" and event["delta_objects_sent"] == 1, event
    assert event["delta_section_bytes_referenced"] > 0, event
    assert subprocess.run([destination]).returncode == 29
    new_objects = set(root.glob("target/proverb-cache/native-v1/*/module-objects/*.o")) - set(objects)
    changed, = new_objects
    driver_cache, = root.glob("target/proverb-cache/linked-v1/*")
    direct = root / "driver-direct"
    run(linker, "--proverb-main", "--audit", "--cache-dir", driver_cache, "--previous", driver_base,
        "-o", direct, importer, changed)
    assert destination.read_bytes() == direct.read_bytes()
    current = [changed if obj == provider else obj for obj in objects]
    reference = root / "from-objects"
    run(*common, "--previous", base, "-o", reference, *current)
    assert subprocess.run([reference]).returncode == 29
    # The addressed replay can use the validated predecessor for its retained
    # object while the changed object arrives in the compiler's delta frame.
    overlay_cache = root / "overlay-cache"
    overlay_base = root / "overlay-base"
    overlay_flags = [linker, "--proverb-main", "--content-addressed", "--cache-dir", overlay_cache]
    run(*overlay_flags, "-o", overlay_base, *objects)
    corrupt_cache = root / "corrupt-overlay"
    shutil.copytree(overlay_cache, corrupt_cache)
    recipe, = corrupt_cache.glob("overlay-recipe-v2-*")
    data = bytearray(recipe.read_bytes())
    data[-1] ^= 1
    recipe.write_bytes(data)
    repaired = run(*[corrupt_cache if flag == overlay_cache else flag for flag in overlay_flags],
                   "--previous", overlay_base, "--stats", "-o", replay, *current,
                   capture_output=True)
    assert b"objects in audited image" not in repaired.stderr, repaired.stderr
    assert replay.read_bytes() == reference.read_bytes()
    retained_offline = importer.with_suffix(".retained-offline")
    edited_offline = changed.with_suffix(".edited-offline")
    overlay_generation, = overlay_cache.glob("overlay-state-v1-*")
    frame = bytes.fromhex(overlay_generation.name.removeprefix("overlay-state-v1-"))
    body = changed.read_bytes()
    frame += struct.pack("<QQ", current.index(changed), len(body)) + body
    importer.rename(retained_offline)
    changed.rename(edited_offline)
    try:
        patched = run(*overlay_flags, "--object-delta-v1", "--previous", overlay_base,
                      "--stats", "-o", replay, *current, input=frame, capture_output=True)
        assert b"patched 1 of 3 objects in audited image" in patched.stderr, patched.stderr
        assert replay.read_bytes() == reference.read_bytes()
    finally:
        retained_offline.replace(importer)
        edited_offline.replace(changed)
    run(*overlay_flags, "--check-image", replay, *current)
    undo = root / "overlay-undo"
    chained = run(*overlay_flags, "--previous", replay, "--stats", "-o", undo, *objects,
                  capture_output=True)
    assert b"patched 1 of 3 objects in audited image" in chained.stderr, chained.stderr
    assert undo.read_bytes() == overlay_base.read_bytes()

    delta = [*common, "--content-addressed", "--object-delta-v1", "--previous", base, "--stats",
             "-o", replay, *current]
    body = changed.read_bytes()
    stream = bytes.fromhex(generation) + struct.pack("<QQ", current.index(changed), len(body)) + body
    offline = changed.with_suffix(".offline")
    changed.rename(offline)
    try:
        transferred = run(*delta, input=stream, capture_output=True)
        assert b"accepted object delta: 1 supplied" in transferred.stderr, transferred.stderr
        assert replay.read_bytes() == reference.read_bytes()
    finally:
        offline.replace(changed)
    for invalid in (bytes(32) + stream[32:], stream[:-1], stream + stream[32:]):
        recovered = run(*delta, input=invalid, capture_output=True)
        assert b"ignored stale or invalid object delta" in recovered.stderr
        assert replay.read_bytes() == reference.read_bytes()


def insert_compiler_module(compiler, linker, work):
    # Fresh checkouts have distinct paths and the second package inserts a
    # module before both original ones. Use the actual compiler's cached ELF.
    def compile_parts(root, modules):
        src = root / "src"
        src.mkdir(parents=True)
        manifest = root / "Proverb.toml"
        manifest.write_text('[package]\nname = "identity"\n')
        for name in modules:
            (src / f"{name}.prvb").write_text(f"pub fn value() -> u32 {{ {len(name)}u32 }}\n")
        declarations = " ".join(f"mod {name};" for name in modules)
        expression = " + ".join(f"{name}::value()" for name in modules)
        (src / "main.prvb").write_text(f"{declarations} fn main() -> u32 {{ {expression} }}\n")
        run(compiler, "build", "--manifest-path", manifest, "-o", root / "hosted")
        result = {}
        for obj in root.glob("target/proverb-cache/native-v1/*/module-objects/*.o"):
            definitions = subprocess.check_output(["nm", "--defined-only", obj], text=True).split()
            for name in modules:
                symbol = "pv_dev_" + f"identity::{name}::value".encode().hex()
                if symbol in definitions:
                    result[name] = (obj, symbol)
        assert set(result) == set(modules)
        return result

    old = compile_parts(work / "identity-old", ["beta", "gamma"])
    new = compile_parts(work / "identity-new", ["alpha", "beta", "gamma"])
    entry = work / "identity.s"
    entry.write_text(".globl _start\n_start: call " + old["beta"][1] +
                     "\nmov %eax,%ebx\ncall " + old["gamma"][1] +
                     "\nlea (%rbx,%rax),%edi\nmov $60,%eax\nsyscall\n")
    obj = entry.with_suffix(".o")
    run("as", "-o", obj, entry)
    cache = work / "identity-cache"
    image = work / "identity-image"
    def link(parts):
        objects = [obj, *(parts[name][0] for name in sorted(parts))]
        result = run(linker, "--cache-dir", cache, "--stats", "--audit", "--previous", image,
                     "-o", image, *objects, capture_output=True)
        run(linker, "--cache-dir", cache, "--check-image", image, *objects)
        assert subprocess.run([image]).returncode == 9
        return result.stderr
    link(old)
    stats = link(new)
    assert b"reused 3 of 4" in stats, stats


def grow_earlier_module(linker, work):
    directory = work / "placement"
    directory.mkdir()
    def assemble(name, text):
        source = directory / f"{name}.s"
        obj = directory / f"{name}.o"
        source.write_text(text + '\n.section .note.GNU-stack,"",@progbits\n')
        run("as", "-o", obj, source)
        return obj
    entry = assemble("entry", ".globl _start\n_start: call constant\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    constant = assemble("constant", ".globl constant\nconstant: mov $19,%eax\nret")
    image = directory / "image"
    cache = directory / "cache"
    def link(padding, section=".text"):
        moving = assemble("moving", f".section {section}\n.space {padding},0x90")
        args = [entry, moving, constant]
        result = run(linker, "--audit", "--cache-dir", cache, "--stats", "--previous", image,
                     "-o", image, *args, capture_output=True)
        assert subprocess.run([image]).returncode == 19
        run(linker, "--cache-dir", cache, "--check-image", image, *args)
        return result.stderr
    link(16)
    assert b"reused 2 of 3" in link(8192)
    # Losing generation metadata discards only the placement optimization.
    for metadata in cache.glob("placement-v4-*"):
        metadata.write_bytes(b"interrupted write")
    link(8192)
    # Expanding the read-only load segment changes text's file offset while
    # preserving its virtual address. Reuse must read the old file offsets.
    link(16, ".rodata")
    small = image.stat().st_size
    assert b"reused 2 of 3" in link(8192, ".rodata")
    assert image.stat().st_size > small


def generation_collection(linker, work):
    root = work / "retention"
    root.mkdir()
    cache = root / "cache"
    images = []
    objects = []
    for i in range(3):
        asm = root / f"{i}.s"
        obj = asm.with_suffix(".o")
        image = root / f"image-{i}"
        asm.write_text(f".text\n.globl _start\n_start: mov ${i}, %edi\nmov $60, %eax\nsyscall\n")
        run("as", "-o", obj, asm)
        run(linker, "--cache-dir", cache, "-o", image, obj)
        images.append(image)
        objects.append(obj)
        # Order images deterministically even on coarse-resolution filesystems.
        blob, = [p for p in cache.glob("generation-*") if p.read_bytes() == image.read_bytes()]
        os.utime(blob, (100 + i, 100 + i))
    other = cache / "unrelated"
    other.write_text("keep")
    unrelated_receipt = cache / ("image-v1-" + "a" * 64)
    unrelated_receipt.write_text("foreign data")
    assert len(list(cache.glob("image-v1-*"))) == 7
    result = run(linker, "gc-generations", cache, "0", images[0], capture_output=True)
    assert b"removed 1 cached generations" in result.stdout
    assert other.read_text() == "keep"
    assert unrelated_receipt.read_text() == "foreign data"
    assert len(list(cache.glob("image-v1-*"))) == 5
    for i, (image, obj) in enumerate(zip(images, objects)):
        assert subprocess.run([image]).returncode == i
        run(linker, "--check-image", image, "--cache-dir", cache, obj)
        output = root / f"restored-{i}"
        link = run(linker, "--stats", "--cache-dir", cache, "-o", output, obj, capture_output=True)
        assert (b"reused audited executable" in link.stderr) == (i != 1)
        assert output.read_bytes() == image.read_bytes()


def replay_section_growth(linker, work):
    root = work / "replay-growth"
    root.mkdir()

    def assemble(name, code):
        source = root / f"{name}.s"
        output = source.with_suffix(".o")
        source.write_text(".text\n" + code)
        run("as", "-o", output, source)
        return output

    def entry(name, body):
        return assemble(name, f".global _start\n_start: {body}\nmov %eax,%edi\nmov $60,%eax\nsyscall\n")

    def body(name, before, instructions):
        return assemble(name, f".global answer\n{before}\nanswer: {instructions}\nret\n")

    caller = entry("caller", "call answer")
    answer = body("answer", "", "mov $41,%eax")
    tail = assemble("tail", ".global spare\nspare: mov $44,%eax\nret\n.space 96,0x90\n")
    image = root / "initial"
    cache = root / "seed"
    run(linker, "--cache-dir", cache, "-o", image, caller, answer, tail)
    assert subprocess.run([image]).returncode == 41

    def edit(label, inputs, expected, should_patch, previous=image, state=cache):
        copies = [root / (label + suffix) for suffix in ("-fast", "-full")]
        outputs = []
        for cache_copy, mode in zip(copies, ([], ["--audit"])):
            shutil.copytree(state, cache_copy, copy_function=os.link)
            output = cache_copy.with_suffix(".bin")
            result = run(linker, *mode, "--cache-dir", cache_copy, "--previous", previous,
                         "--stats", "-o", output, *inputs, capture_output=True)
            if not mode:
                assert (b"objects in audited image" in result.stderr) == should_patch, result.stderr
            assert subprocess.run([output]).returncode == expected
            outputs.append(output)
        assert outputs[0].read_bytes() == outputs[1].read_bytes()
        run(linker, "--cache-dir", copies[0], "--check-image", outputs[0], *inputs)
        return outputs[0], copies[0]

    grown_caller = entry("grown-caller", "nop\ncall answer")
    grown_answer = body("grown-answer", "", "nop\nmov $42,%eax")
    grown, grown_state = edit("grow", [grown_caller, grown_answer, tail], 42, True)
    edit("shrink", [caller, answer, tail], 41, True, grown, grown_state)
    moved = body("moved", "nop", "mov $43,%eax")
    edit("move-export", [grown_caller, moved, tail], 43, False)
    new_import = body("new-import", "", "call spare")
    edit("new-import", [grown_caller, new_import, tail], 44, False)
    larger = body("larger", "", ".space 32,0x90\nmov $45,%eax")
    edit("outgrow-slot", [caller, larger, tail], 45, False)
    mapping_end = assemble("mapping-end", ".global spare\nspare: mov $44,%eax\nret\n.space 97,0x90\n")
    edit("changed-mapping-end", [caller, answer, mapping_end], 41, False)


def grow_sibling_section(linker, work):
    root = work / "section-growth"
    root.mkdir()
    entry = root / "caller.o"
    src = root / "input.s"
    src.write_text(".text\n.globl _start\n_start: mov datum(%rip),%edi\nmov $60,%eax\nsyscall\n")
    run("as", "-o", entry, src)
    data = root / "data.o"
    cache = root / "cache"
    previous = []
    for generation, length in enumerate([8, 8192]):
        src.write_text(f'.section .data.buffer,"aw"\n.space {length}\n'
                       '.section .data.value,"aw"\n.globl datum\ndatum: .long 13\n')
        run("as", "-o", data, src)
        image = root / str(generation)
        result = run(linker, "--audit", "--stats", "--cache-dir", cache, *previous, "-o", image,
                     entry, data, capture_output=True)
        assert subprocess.run([image]).returncode == 13
        if previous:
            assert b"reused 1 of 2" in result.stderr, result.stderr
        previous = ["--previous", image]

    # A clean link and a link from generation zero place datum differently.
    compact = root / "compact"
    run(linker, "--cache-dir", cache, "-o", compact, entry, data)
    assert compact.read_bytes() != image.read_bytes()
    for base_args, expected in [([], compact), (["--previous", root / "0"], image)]:
        restored = root / "restored"
        hit = run(linker, "--stats", "--cache-dir", cache, *base_args, "-o", restored,
                  entry, data, capture_output=True)
        assert b"reused audited executable" in hit.stderr
        assert restored.read_bytes() == expected.read_bytes()


def audit_stub_generations(linker, work):
    directory = work / "stub-lineage"
    directory.mkdir()
    cache = directory / "cache"
    # Both definitions exist in every generation. Only the importing object
    # changes, making a previously unreferenced canonical function reachable.
    provider = directory / "provider.o"
    asm = directory / "provider.s"
    asm.write_text(".text\n" + "".join(
        f".globl {name}\n.type {name},@function\n{name}: add ${value},%edi\nret\n"
        for name, value in (("pv_dev_61", 3), ("pv_dev_62", 7))))
    run("as", "-o", provider, asm)
    generations = []
    for index, names in enumerate([["pv_dev_62"], ["pv_dev_61", "pv_dev_62"], ["pv_dev_61"]]):
        asm = directory / f"{index}.s"
        obj = asm.with_suffix(".o")
        exe = directory / f"image-{index}"
        calls = "".join(f"call {name}\n" for name in names)
        asm.write_text(".globl _start\n_start:\nxor %edi,%edi\n" + calls + "mov $60,%eax\nsyscall\n")
        run("as", "-o", obj, asm)
        previous = ["--previous", generations[-1][0]] if generations else []
        linked = run(linker, "--stats", "--audit", "--cache-dir", cache, *previous, "-o", exe,
                     obj, provider, capture_output=True)
        if previous:
            assert b"reused 1 of 2" in linked.stderr, linked.stderr
        generations.append((exe, obj))
    for (exe, obj), expected in zip(generations, [7, 10, 3], strict=True):
        run(linker, "--cache-dir", cache, "--check-image", exe, obj, provider)
        assert subprocess.run([exe]).returncode == expected
    # A changed byte beyond the five-byte jump must fail the independent
    # verifier even though execution of the stub never reaches it.
    exe, obj = generations[0]
    original = exe.read_bytes()
    # The selected generation has exactly one 16-byte slot at the end.
    assert original[-16] == 0xe9
    for label, offset, reason in [("opcode", -16, b"stub does not jump"),
                                  ("displacement", -15, b"stub does not jump"),
                                  ("tail", -1, b"padding")]:
        damaged = bytearray(original)
        damaged[offset] ^= 1
        candidate = directory / f"stub-{label}"
        candidate.write_bytes(damaged)
        result = subprocess.run([linker, "--check-image", candidate, obj, provider], capture_output=True)
        assert result.returncode and reason in result.stderr, result.stderr


def competing_generations(linker, work):
    root = work / "publication"
    root.mkdir()
    image = root / "image"
    cache = root / "receipts"
    def build_input(status):
        source = root / f"exit-{status}.s"
        source.write_text(f".text\n.globl _start\n_start:\nmov ${status},%edi\nmov $60,%eax\nsyscall\n"
                          f".space 1048593, {status}\n")
        obj = source.with_suffix(".o")
        run("as", "-o", obj, source)
        return obj

    objects = {n: build_input(n) for n in (7, 19)}
    args = [linker, "--audit", "--cache-dir", cache, "--previous", image, "-o", image]
    run(*args, objects[7])
    old = image.read_bytes()
    # A blocked platform linker supplies a deterministic interruption point after
    # private output creation. Kill the whole group before it can publish.
    marker = root / "entered"
    wrapper = root / "wait-linker"
    wrapper.write_text('#!/bin/sh\necho ready > "$READY_FILE"\nexec sleep 120\n')
    wrapper.chmod(0o700)
    child = subprocess.Popen([*args, "--entry", "missing", "--fallback", wrapper, objects[7]],
                             env=dict(os.environ, READY_FILE=str(marker)), start_new_session=True,
                             stderr=subprocess.DEVNULL)
    try:
        deadline = time.monotonic() + 10
        while not marker.exists():
            assert child.poll() is None and time.monotonic() < deadline
            time.sleep(0.01)
    finally:
        if child.poll() is None:
            os.killpg(child.pid, signal.SIGKILL)
        child.wait()
    assert image.read_bytes() == old
    # Every observed generation must be executable while writers share receipts
    # and publish by rename. The last publisher can be either input.
    children = [subprocess.Popen([*args, obj]) for obj in list(objects.values()) * 3]
    try:
        while any(child.poll() is None for child in children):
            assert subprocess.run([image]).returncode in objects
    finally:
        codes = [child.wait() for child in children]
    assert codes == [0] * len(children)
    chosen = subprocess.run([image]).returncode
    run(linker, "--check-image", image, "--cache-dir", cache, objects[chosen])
    run(*args, objects[7])
    assert image.read_bytes() == old


def standalone_reports(linker, work):
    """Both ELF entry paths dispatch the same table and preserve its wire ABI."""
    asm = Path(__file__).resolve().parents[2] / "compiler/crates/driver/src/test_start_x86_64.S"
    launcher = work / "launcher.o"
    run("as", "-o", launcher, asm)
    table = work / "reports.s"
    table.write_text("""
.text
pass: xor %eax, %eax
      ret
fail: movabs $0x89abcdef00000001, %rax
      ret
invalid: mov $2, %eax
         ret
trap: ud2
memory:
    sub $24, %rsp
    movabs $0x6867666564636261, %rax
    mov %rax, (%rsp)
    lea 1(%rsp), %rdi
    mov %rsp, %rsi
    mov $7, %edx
    call pv_test_memmove
    lea 1(%rsp), %rcx
    cmp %rcx, %rax
    jne bad_memory
    movabs $0x6766656463626161, %rcx
    cmp %rcx, (%rsp)
    jne bad_memory
    mov %rsp, %rdi
    lea 1(%rsp), %rsi
    mov $7, %edx
    call pv_test_memmove
    cmp %rsp, %rax
    jne bad_memory
    movabs $0x6767666564636261, %rcx
    cmp %rcx, (%rsp)
    jne bad_memory
    mov %rsp, %rdi
    mov $0x1234, %esi
    mov $8, %edx
    call pv_test_memset
    cmp %rsp, %rax
    jne bad_memory
    movabs $0x3434343434343434, %rcx
    cmp %rcx, (%rsp)
    jne bad_memory
    xor %eax, %eax
    add $24, %rsp
    ret
bad_memory:
    ud2
.section .rodata
.globl pv_test_count, pv_test_entries
pv_test_count: .quad 5
pv_test_entries: .long pass - ., fail - ., invalid - ., trap - ., memory - .
.section .note.GNU-stack,"",@progbits
""")
    obj = work / "reports.o"
    run("as", "-o", obj, table)
    nonce = "0123456789abcdef" * 2
    report = work / "standalone-report"
    for name, command in [("host", ["cc"]), ("native", [linker, "--audit", "--entry", "pv_test_start"])]:
        image = work / ("report-" + name)
        run(*command, "-o", image, obj, launcher)
        for index, response in [("0", b"P\n"), ("1", b"F" + bytes.fromhex("efcdab89")), ("4", b"P\n")]:
            run(image, index, report, nonce)
            assert report.read_bytes() == nonce.encode() + response
        for index, token in [("2", nonce), ("5", nonce), ("", nonce), ("+0", nonce),
                             ("0xyz", nonce), ("9" * 30, nonce), ("3", nonce[:-1]),
                             ("3", nonce + "x")]:
            report.unlink(missing_ok=True)
            assert subprocess.run([image, index, report, token]).returncode == 2
            assert not report.exists()
        assert subprocess.run([image, "0", work / "missing" / "report", nonce]).returncode == 2


def compiler_test_abort(compiler, linker, work):
    """A generated fatal check must fail its child and preserve its diagnostic."""
    root = work / "native-test-abort"
    (root / "src").mkdir(parents=True)
    (root / "Proverb.toml").write_text('[package]\nname = "native-test-abort"\n')
    (root / "src/lib.prvb").write_text("""
#[test] fn a_fails() { assert(false); }
#[test] fn b_runs_after_failure() { assert(true); }
""")
    shadow = root / "shadow-bin"
    installed = root / "bin"
    shadow.mkdir()
    installed.mkdir()
    (shadow / "proverb-link").write_text("regular file without execute permission")
    selected_linker = installed / "proverb-link"
    selected_linker.symlink_to(Path(linker).resolve())
    modes = [
        ("auto", Path(linker).resolve(), False),
        ("auto", root / "missing-linker", True),
        ("system", Path(linker).resolve(), False),
    ]
    source = root / "src/lib.prvb"
    original = source.read_text()
    for index, (mode, program, fallback) in enumerate(modes):
        # Vary the input so cache hits cannot hide an untested link route.
        env = dict(os.environ, PROVERB_LINK=str(program))
        if index == 0:
            env["PROVERB_LINK"] = "proverb-link"
            env["PATH"] = os.pathsep.join((str(shadow), str(installed), os.environ["PATH"]))
        source.write_text(original.replace("assert(true);", f"assert({index}u32 == {index}u32);"))

        def run_tests(*selection):
            return subprocess.run(
                [compiler, "test", "--lib", "--dev-linker", mode, "--timings",
                 *selection, "--", "--format", "json", "--test-threads", "1"],
                cwd=root, env=env, capture_output=True, text=True,
            )

        result = run_tests()
        assert result.returncode == 1, (result.stdout, result.stderr)
        assert ("dev linker fallback:" in result.stderr) == fallback, result.stderr
        if mode == "auto":
            assert "test-native-link" in result.stderr, result.stderr
        events = [json.loads(line) for line in result.stdout.splitlines()]
        outcomes = {event["name"]: event for event in events if event["event"] == "finished"}
        assert outcomes["a_fails"]["status"] == "failed", events
        assert outcomes["a_fails"]["stderr"]["text"] == "proverb: assertion failed\n", events
        assert outcomes["a_fails"]["code"] is None, events
        assert outcomes["b_runs_after_failure"]["status"] == "ok", events
        if index == 0:
            focused = run_tests("b_runs_after_failure")
            assert focused.returncode == 0, (focused.stdout, focused.stderr)
            assert "test-executable            1 reused" in focused.stderr, focused.stderr
            assert "test-native-link" not in focused.stderr, focused.stderr
            finished = [row for line in focused.stdout.splitlines()
                        if (row := json.loads(line))["event"] == "finished"]
            assert [row["name"] for row in finished] == ["b_runs_after_failure"]
            cache, = root.glob("target/proverb-cache/linked-v1/*")
            executable, = cache.glob("generation-*")
            assert not list(root.glob("target/proverb-cache/v1/*/test-artifacts/*"))
            executable.write_bytes(b"damaged native runner")
            rebuilt = run_tests()
            assert rebuilt.returncode == 1, (rebuilt.stdout, rebuilt.stderr)
            assert "test-native-link" in rebuilt.stderr, rebuilt.stderr
            assert executable.read_bytes().startswith(b"\x7fELF")

            # Add a newer generation, then ask retention to evict the test image.
            source.write_text(source.read_text() + "\n#[test] fn c_another_test() {}\n")
            assert run_tests().returncode == 1
            newest, = (path for path in cache.glob("generation-*") if path != executable)
            os.utime(executable, (100, 100))
            os.utime(newest, (101, 101))
            run(Path(linker).resolve(), "gc-generations", cache, "0")
            assert not executable.exists()
            source.write_text(original.replace("assert(true);", "assert(0u32 == 0u32);"))
            after_eviction = run_tests()
            assert after_eviction.returncode == 1, after_eviction.stderr
            assert "test-native-link" in after_eviction.stderr, after_eviction.stderr
            assert executable.exists()
            selected_linker.unlink()
            selected_linker.write_text("#!/bin/sh\necho replacement linker >&2\nexit 2\n")
            selected_linker.chmod(0o700)
            fallback_after_change = run_tests()
            assert fallback_after_change.returncode == 1, fallback_after_change.stderr
            assert "dev linker fallback: replacement linker" in fallback_after_change.stderr


def fanout(linker, work, data, count=24):
    directory = work / ("data-fanout" if data else "call-fanout")
    directory.mkdir()
    def assemble(name, text):
        source = directory / f"{name}.s"
        obj = directory / f"{name}.o"
        source.write_text(text + '\n.section .note.GNU-stack,"",@progbits\n')
        run("as", "-o", obj, source)
        return obj

    caller = "mov datum(%rip), %eax" if data else "call pv_dev_6162"
    refs = [assemble(f"caller{i}", f".text\n.globl c{i}\nc{i}:\n{caller}\nret") for i in range(count)]
    calls = "".join(f"call c{i}\nadd %eax, %ebx\n" for i in range(count))
    unused_import = ".globl datum\n" if data else ""
    start = assemble("entry", unused_import + ".text\n.globl _start\n_start:\nxor %ebx,%ebx\n" +
                     calls + "mov %ebx,%edi\nmov $60,%eax\nsyscall")
    if data:
        assert "U datum" in subprocess.check_output(["nm", "-u", start], text=True)
    image = directory / "image"
    args = [linker, "--stats", "--audit", "--cache-dir", directory / "cache",
            "--previous", image, "-o", image, start, *refs]
    for padding, value in [(0, 1), (8192, 2)]:
        body = (f".data\n.space {padding}\n.globl datum\ndatum: .long {value}" if data else
                f".text\n.space {padding}\n.globl pv_dev_6162\n.type pv_dev_6162,@function\n"
                f"pv_dev_6162: mov ${value},%eax\nret")
        target = assemble("target", body.replace(".space 0\n", ""))
        result = run(*args, target, capture_output=True)
        assert subprocess.run([image]).returncode == count * value
        if padding:
            # Stable call stubs isolate the move. A moved data address changes
            # every PC-relative load; only the process entry remains reusable.
            hits = 1 if data else count + 1
            assert f"reused {hits} of {count + 2}".encode() in result.stderr, result.stderr


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler")
    parser.add_argument("linker")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.compiler, str(Path(args.linker).resolve()), Path(directory))
        compiler_executable_abort(str(Path(args.compiler).resolve()), args.linker, Path(directory))
        audit_stub_generations(args.linker, Path(directory))
        nested_function_identity(args.compiler, args.linker, Path(directory))
        insert_dependency(args.compiler, args.linker, Path(directory))
        compiler_import_index(args.compiler, args.linker, Path(directory))
        insert_compiler_module(args.compiler, args.linker, Path(directory))
        grow_earlier_module(args.linker, Path(directory))
        generation_collection(args.linker, Path(directory))
        replay_section_growth(args.linker, Path(directory))
        grow_sibling_section(args.linker, Path(directory))
        standalone_reports(args.linker, Path(directory))
        compiler_test_abort(str(Path(args.compiler).resolve()), args.linker, Path(directory))
        competing_generations(args.linker, Path(directory))
        fanout(args.linker, Path(directory), data=False)
        fanout(args.linker, Path(directory), data=True)
        forced_move(str(Path(args.linker).resolve()), Path(directory))

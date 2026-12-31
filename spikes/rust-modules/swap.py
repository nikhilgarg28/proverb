#!/usr/bin/env python3
"""Replaces modules of a Rust crate by Proverb ones, in four steps.

    swap.py <to-rust> <manifest of the crate> <module>=<file.prvb>..

1. outline: each module's types and signatures as Rust, with stub bodies
2. ask Rust: rustdoc reads the crate with the outlines in place
3. check: Proverb checks each module against those signatures, and its
   generated Rust takes the outline's place
4. the caller runs cargo as usual

It writes `src/<module>.rs` of the crate it is given, so give it a copy.
`RUSTC_BOOTSTRAP` turns on rustdoc's JSON, which is unstable, in the pinned
Rust release.
"""
import json, os, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).parent


def main():
    tool, manifest = sys.argv[1], Path(sys.argv[2]).resolve()
    modules = dict(a.split("=", 1) for a in sys.argv[3:])
    meta = json.loads(run("cargo", "metadata", "--format-version", "1", "--no-deps",
                          "--manifest-path", manifest))
    package = next(p for p in meta["packages"] if Path(p["manifest_path"]) == manifest)
    crate = package["name"].replace("-", "_")
    out = Path(meta["target_directory"]) / "doc"
    src = manifest.parent / "src"
    file = lambda m: src / (m.replace("::", "/") + ".rs")
    times = {}

    start = time.time()
    for name, path in modules.items():
        put(file(name), run(tool, "outline", crate, path))
    times["outline"] = time.time() - start

    start = time.time()
    used = {p for f in modules.values() for line in open(f) if line.startswith("use ")
            for p in [line[4:].split("::")[0]]}
    local = {d["name"].replace("-", "_"): d["name"] for d in package["dependencies"] if d.get("path")}
    docs = [out / f"{crate}.json"]
    env = dict(os.environ, RUSTC_BOOTSTRAP="1")
    for name in [package["name"], *(local[u] for u in sorted(used & local.keys()))]:
        run("cargo", "rustdoc", "--quiet", "--manifest-path", manifest, "-p", name, "--lib", "--",
            "-Zunstable-options", "--output-format", "json", "--document-private-items", env=env)
        docs.append(out / f"{name.replace('-', '_')}.json")
    times["ask Rust"] = time.time() - start

    start = time.time()
    sources = [f"// file: {crate}/{m.replace('::', '/')}/mod.prvb\n{open(f).read()}"
               for m, f in modules.items()]
    generated = {}
    for name, path in modules.items():
        facade = run(sys.executable, HERE / "facade.py", path, crate, *modules, "--", *docs)
        program = out / f"{crate}.{name.replace('::', '.')}.prvb"
        program.write_text("\n".join(sources) + facade)
        generated[name] = run(tool, "module", f"{crate}::{name}", program)
    for name, text in generated.items():
        note = f"// @generated from {Path(modules[name]).name} by Proverb. Do not edit.\n"
        put(file(name), note + text)
    times["check"] = time.time() - start
    print(", ".join(f"{k} {v:.2f} s" for k, v in times.items()))


def put(path, text):
    done = subprocess.run(["rustfmt", "--edition", "2024"], input=text, capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"{path}: {done.stderr}\n{text}")
    path.write_text(done.stdout)


def run(*command, env=None):
    done = subprocess.run(list(map(str, command)), capture_output=True, text=True, env=env)
    if done.returncode:
        sys.exit(f"{' '.join(map(str, command[:3]))} failed\n{done.stderr}")
    if done.stderr:
        print(done.stderr, end="", file=sys.stderr)
    return done.stdout


main()

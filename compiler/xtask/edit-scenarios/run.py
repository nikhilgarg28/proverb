"""Measure an edit sequence and check every warm executable against a clean build."""
import argparse
import json
import hashlib
import os
import platform
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import time
import re

from gen import EDIT_MODULE, edit, generate

REJECTIONS = {
    "missing-name": ("P0100", "fn rejected() -> u32 { missing() }"),
    "wrong-type": ("P0200", "fn rejected() -> u32 { true }"),
    "false-contract": ("P0312", "fn rejected(x: u32) -> (r: u32) gives(@(r === x)) { 0u32 }"),
}


def rejection(tool, root, code, verify):
    image = root / "image"
    previous = image.read_bytes() if image.exists() else None
    flags = ["--verify-incremental"] if verify else []
    result = subprocess.run([tool, "build", "--json", *flags, "--backend", "cranelift", "-o", image],
                            cwd=root, text=True, capture_output=True)
    if result.returncode != 1:
        raise RuntimeError(f"expected compiler rejection, got {result.returncode}: {result.stderr}")
    diagnostics = [json.loads(line.replace(str(root) + os.sep, "")) for line in result.stdout.splitlines()]
    if code not in [d.get("code") for d in diagnostics]:
        raise RuntimeError(f"expected {code}, got {diagnostics}")
    if previous != (image.read_bytes() if image.exists() else None):
        raise RuntimeError("rejected build published an executable")
    return diagnostics



def build(tool, root, env, features, verify=False, linker="system"):
    timings = root / "times.json"
    image = root / "image"
    subprocess.run([tool, "build", *(["--verify-incremental"] if verify else []), "--backend", "cranelift", "--dev-linker", linker, *features, "--timings-json", timings,
                    "-o", image], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    return json.loads(timings.read_text()), image


def store_bytes(package):
    # Outside the measured interval. Include indices and linker state as well
    # as payloads so a new storage backend cannot hide its overhead.
    return sum(path.stat().st_size for path in (package / "target/proverb-cache").rglob("*") if path.is_file())


def run(args, directory):
    warm = directory / "warm"
    generate(warm, args.modules, args.functions)
    for name, value in (("original", 7), ("replacement", 9), ("earlier", 19)):
        dependency = directory / name
        (dependency / "src").mkdir(parents=True)
        (dependency / "Proverb.toml").write_text(f'[package]\nname = "{name}"\n')
        (dependency / "src/lib.prvb").write_text(f"pub fn seed() -> u32 {{ {value}u32 }}")
    manifest = warm / "Proverb.toml"
    package = manifest.read_text() + "\n[features]\nalternate = []\n\n[dependencies]\n"
    original_graph = 'zz = { path = "../original" }\n'
    expanded_graph = 'aa = { path = "../earlier" }\n' + original_graph
    graph_edits = {"dep-add": expanded_graph,
                   "dep-retarget": expanded_graph.replace("../original", "../replacement")}
    entry = warm / "src/main.prvb"
    source = entry.read_text().replace("fn main()", '#[cfg(not(feature = "alternate"))]\nfn main()')
    source = source.replace("::f0(7u32)", "::f0(zz::seed())")
    entry.write_text(source + '#[cfg(feature = "alternate")]\nfn main() -> u32 { 8u32 }\n')
    # Keep the original source tree so each edit, including a physical module
    # move, can be undone exactly without disturbing cached artifacts.
    original = {p.name: p.read_text() for p in (warm / "src").glob("*.prvb")}
    rng = random.Random(args.seed)
    scenarios = ["body", "helper", "struct", "signature", "shift", "reset"]
    proof_edits = ["proof-base", "proof-only"]
    history_edits = ["rename", "move", "branch-switch", "undo"]
    sequence = ["cold", "noop", *proof_edits, "reset", *scenarios, *history_edits, "cfg", "environment"]
    for invalid in REJECTIONS:
        sequence.extend([invalid, "reset"])
    sequence.extend(rng.choices([*scenarios, *history_edits, *REJECTIONS], k=args.random_edits))
    sequence.extend(["reset", *graph_edits, "reset"])
    results = []
    for scenario in sequence:
        env = os.environ.copy()
        if scenario == "environment":
            env["PROVERB_UNUSED_BENCHMARK_INPUT"] = "changed"
        selected = package + graph_edits.get(scenario, original_graph)
        if manifest.read_text() != selected:
            manifest.write_text(selected)
        for name in ("main.prvb", "m0.prvb", "m1.prvb"):
            path = warm / "src" / name
            if not path.exists() or path.read_text() != original[name]:
                path.write_text(original[name])
        (warm / "src/relocated.prvb").unlink(missing_ok=True)
        if scenario in history_edits:
            edit(warm, "reset")
            if scenario == "rename":
                (warm / "src/m0.prvb").write_text(original["m0.prvb"].replace("fn f0(", "fn renamed("))
                (warm / "src/m1.prvb").write_text(original["m1.prvb"].replace("m0::f0(", "m0::renamed("))
            elif scenario == "move":
                (warm / "src/m0.prvb").rename(warm / "src/relocated.prvb")
                entry.write_text(original["main.prvb"].replace("mod m0;", "mod relocated;"))
                (warm / "src/m1.prvb").write_text(original["m1.prvb"].replace("super::m0::", "super::relocated::"))
            elif scenario == "branch-switch":
                # Restore a different multi-file tree sharing the same output.
                edit(warm, "body")
                (warm / "src/m0.prvb").write_text(original["m0.prvb"].replace("1u32 } else", "2u32 } else"))
        if scenario in scenarios or scenario in proof_edits:
            edit(warm, scenario)
        features = ["--features", "alternate"] if scenario == "cfg" else []
        if scenario in REJECTIONS:
            edit(warm, "reset")
            with (warm / f"src/m{EDIT_MODULE}.prvb").open("a") as module:
                module.write(REJECTIONS[scenario][1] + "\n")
        with tempfile.TemporaryDirectory(dir=directory) as fresh:
            clean = Path(fresh)
            shutil.copytree(warm / "src", clean / "src")
            shutil.copy(warm / "Proverb.toml", clean)
            if scenario in REJECTIONS:
                code, _ = REJECTIONS[scenario]
                warm_errors = rejection(args.proverb, warm, code, args.verify_incremental)
                cold_errors = rejection(args.proverb, clean, code, False)
                if warm_errors != cold_errors:
                    raise RuntimeError(f"diagnostics differ after {scenario}: {warm_errors} vs {cold_errors}")
                results.append({"edit": scenario, "diagnostics": warm_errors, "store_bytes": store_bytes(warm)})
                continue
            prior = (warm / "image").read_bytes() if scenario == "proof-only" else None
            report, image = build(args.proverb, warm, env, features, args.verify_incremental, args.dev_linker)
            if prior is not None and image.read_bytes() != prior:
                raise RuntimeError("proof-only edit changed the executable")
            selection = next((s for s in report["stages"] if s["stage"] == "dev-link"), {})
            if selection.get("fallback_reason") is not None:
                # Exercise the same object ABI with a forced system fallback.
                reference_env = dict(env, PROVERB_LINK=str(clean / "missing-linker"))
                _, reference = build(args.proverb, clean, reference_env, features, linker=args.dev_linker)
            else:
                _, reference = build(args.proverb, clean, env, features)
            # A native image can have a different layout on each valid history.
            # Verification mode audits its bytes in the linker. Independently
            # execute the clean system-linked reference for either policy.
            if selection.get("linker") != "proverb" and image.read_bytes() != reference.read_bytes():
                raise RuntimeError(f"warm/cold executable disagreement after {scenario}")
            actual = subprocess.run([image], capture_output=True)
            expected = subprocess.run([reference], capture_output=True)
            if (actual.returncode, actual.stdout, actual.stderr) != (
                    expected.returncode, expected.stdout, expected.stderr):
                raise RuntimeError(f"warm/cold execution disagreement after {scenario}")
        results.append({"edit": scenario, "linker": selection.get("linker", "system"),
                        "fallback_reason": selection.get("fallback_reason"), "total_ms": report["total_ms"], "stages": report["stages"], "store_bytes": store_bytes(warm)})
    tests = warm / "src/lib.prvb"
    test_source = """fn focus_value() -> u32 { 7u32 }
#[test] fn check_focus() { assert(focus_value() == 7u32); }
#[test] fn check_other() { assert(3u32 == 3u32); }
"""
    tests.write_text(test_source)
    test_cases = [
        ("test-cold", None), ("test-noop", None), ("test-environment", None),
        ("test-filter-focus", "check_focus"), ("test-filter-edit", "check_focus"),
        ("test-filter-switch", "check_other"), ("test-filter-return", "check_focus"),
    ]
    for label, selected in test_cases:
        env = os.environ.copy()
        if label == "test-environment":
            env["PROVERB_UNUSED_BENCHMARK_INPUT"] = "changed"
        if label == "test-filter-edit":
            tests.write_text(test_source.replace("7u32", "11u32"))
        filters = ["--", selected, "--require-match"] if selected else []
        verify = ["--verify-incremental"] if args.verify_incremental else []
        start = time.perf_counter()
        proc = subprocess.run([args.proverb, "test", "--lib", "--timings", *verify,
                               "--dev-linker", args.dev_linker, *filters],
                              cwd=warm, env=env, check=True, text=True, capture_output=True)
        elapsed = 1000 * (time.perf_counter() - start)
        passed = {name.rsplit("::", 1)[-1] for name in re.findall(r"^test (.+) \.\.\. ok$", proc.stdout, re.M)}
        expected = {selected} if selected else {"check_focus", "check_other"}
        if passed != expected:
            raise RuntimeError(f"{label} ran {passed}, expected {expected}: {proc.stdout}")
        counters = re.findall(r"^\s*([\w-]+)\s+(\d+) reused, (\d+) recomputed", proc.stderr, re.M)
        durations = re.findall(r"^\s*([\w-]+)\s+([\d.]+) ms( worker time)?$", proc.stderr, re.M)
        stages = [{"stage": name, "work_ms" if worker else "ms": float(ms)}
                  for name, ms, worker in durations if name != "total"]
        reason = re.search(r"^dev linker fallback: (.*)$", proc.stderr, re.M)
        results.append({"edit": label, "native_test_link_attempted": any(s["stage"] == "test-native-link" for s in stages),
                        "fallback_reason": reason.group(1) if reason else None,
                        "total_ms": elapsed, "stages": stages,
                        "store_bytes": store_bytes(warm), "reuse": {s: [int(h), int(m)] for s, h, m in counters}})
    attempts = [r for r in results if any(s["stage"] == "dev-link" for s in r.get("stages", []))]
    fallbacks = sum(r["fallback_reason"] is not None for r in attempts)
    test_attempts = [r for r in results if r.get("native_test_link_attempted")]
    test_fallbacks = sum(r["fallback_reason"] is not None for r in test_attempts)
    if args.record:
        history = []
        for result in results:
            row = {k: v for k, v in result.items() if k not in ("stages", "diagnostics")}
            row["recomputed"] = {}
            row["hit_work_ms"] = {}
            row["stage_ms"] = {}
            row["worker_ms"] = {}
            for stage in result.get("stages", []):
                name = stage["stage"]
                if "ms" in stage:
                    row["stage_ms"][name] = row["stage_ms"].get(name, 0) + stage["ms"]
                if "work_ms" in stage:
                    row["worker_ms"][name] = row["worker_ms"].get(name, 0) + stage["work_ms"]
                if "recomputed" in stage:
                    row["recomputed"][name] = row["recomputed"].get(name, 0) + stage["recomputed"]
                if "hit_work_ms" in stage:
                    row["hit_work_ms"][name] = row["hit_work_ms"].get(name, 0) + stage["hit_work_ms"]
                if "input_preparation_ms" in stage:
                    row["link_input_preparation_ms"] = row.get("link_input_preparation_ms", 0) + stage["input_preparation_ms"]
            if "diagnostics" in result:
                row["codes"] = [d["code"] for d in result["diagnostics"]]
            history.append(row)
        revision = subprocess.check_output(["git", "-C", Path(__file__).resolve().parent,
                                            "rev-parse", "HEAD"], text=True).strip()
        tool = shutil.which(args.proverb)
        with open(tool, "rb") as binary:
            compiler_hash = hashlib.file_digest(binary, "sha256").hexdigest()
        record = {"version": 4, "dev_linker": args.dev_linker, "binary_link_attempts": len(attempts),
                  "test_link_attempts": len(test_attempts), "test_link_fallbacks": test_fallbacks,
                  "test_link_fallback_rate": test_fallbacks / len(test_attempts) if test_attempts else None,
                  "binary_link_fallbacks": fallbacks, "binary_link_fallback_rate": fallbacks / len(attempts) if attempts else None, "compiler_sha256": compiler_hash, "revision": revision, "platform": platform.platform(),
                  "modules": args.modules, "functions": args.functions, "seed": args.seed,
                  "verify_incremental": args.verify_incremental, "scenarios": history}
        with args.record.open("a") as output:
            output.write(json.dumps(record, separators=(",", ":")) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dev-linker", choices=("system", "auto"), default="system",
                        help="linker policy for measured binary builds; clean references use the system linker")
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--modules", type=int, default=8)
    parser.add_argument("--functions", type=int, default=12)
    parser.add_argument("--random-edits", type=int, default=8)
    parser.add_argument("--verify-incremental", action="store_true")
    parser.add_argument("--record", type=Path, help="append a versioned JSONL history record")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()
    if args.modules < 6 or args.functions < 2:
        parser.error("edit scenarios require at least six modules and two functions")
    with tempfile.TemporaryDirectory() as tmp:
        run(args, Path(tmp))

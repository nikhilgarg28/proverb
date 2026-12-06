"""Capture real cache entries after each source edit and replay them on local storage."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "compiler/xtask/edit-scenarios"))
from gen import generate, edit

PHASES = ("cold", "noop", "body", "helper", "struct", "signature", "reset", "body-again")
BACKENDS = ("files", "packed", "lmdb", "redb", "sqlite")
ARCHIVES = (("typed-v1", "typed-body"), ("lowered-v1", "lowered-body"),
            ("typed-v1", "module-signatures"))


def capture(compiler, traces):
    traces.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp) / "package"
        generate(root, 32, 16)
        previous = {}
        for phase in PHASES:
            if phase not in ("cold", "noop"):
                edit(root, "body" if phase == "body-again" else phase)
            subprocess.run([compiler, "check", "--manifest-path", root / "Proverb.toml"],
                           check=True, stdout=sys.stderr)
            entries = 0
            changed_encodings = {}
            with (traces / phase).open("wb") as out:
                for namespace, stage in ARCHIVES:
                    archive_dir = root / "target/proverb-cache" / namespace
                    for path in sorted(archive_dir.glob(f"*/{stage}/m-*")):
                        payload = path.read_bytes()[:-32]  # archive-wide checksum trailer
                        pos = 0
                        newest = {}
                        while pos < len(payload):
                            slot, revision, size = struct.unpack_from("<Q32sQ", payload, pos)
                            pos += 48
                            end = pos + size
                            assert end <= len(payload)
                            newest[slot] = (revision, pos, end)
                            pos = end
                        for slot, (revision, start, end) in newest.items():
                            domain = f"{stage}/{path.name}/{slot}/".encode()
                            input_key = domain + revision
                            content = hashlib.sha256(payload[start:end]).digest()
                            if previous.get(input_key, content) != content:
                                changed_encodings[stage] = changed_encodings.get(stage, 0) + 1
                            previous[input_key] = content
                            key = hashlib.sha256(input_key + content).digest()
                            out.write(key + struct.pack("<I", end - start))
                            out.write(payload[start:end])
                            entries += 1
            assert entries > 500, (phase, entries)
            # These ordinary runtime bodies have item-relative source positions.
            assert not changed_encodings, (phase, changed_encodings)
            print(json.dumps({"phase": phase, "changed_encodings": changed_encodings}), file=sys.stderr)


def replay(binary, traces, samples):
    results = {}
    counts = {}
    for iteration in range(samples):
        # Rotate the first backend to spread startup and page-cache effects.
        order = BACKENDS[iteration % len(BACKENDS):] + BACKENDS[:iteration % len(BACKENDS)]
        for backend in order:
            with tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                for phase in PHASES:
                    result = subprocess.check_output([binary, backend, root, traces / phase], text=True)
                    total, hits, elapsed = result.split()
                    observed = (int(total), int(hits))
                    assert counts.setdefault(phase, observed) == observed
                    if phase == "cold":
                        assert observed[1] == 0
                    if phase in ("noop", "reset", "body-again"):
                        assert observed[1] == observed[0]
                    results.setdefault((backend, phase), []).append(float(elapsed))
    print(json.dumps({"samples": samples, "entries_and_hits": counts, "median_ms": {
        backend: {phase: round(statistics.median(results[backend, phase]), 3) for phase in PHASES}
        for backend in BACKENDS}}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    capture_args = commands.add_parser("capture")
    capture_args.add_argument("compiler")
    replay_args = commands.add_parser("replay")
    replay_args.add_argument("binary")
    replay_args.add_argument("--samples", type=int, default=5)
    for sub in (capture_args, replay_args):
        sub.add_argument("traces", type=Path)
    args = parser.parse_args()
    if args.command == "capture":
        capture(args.compiler, args.traces)
    else:
        replay(args.binary, args.traces, args.samples)

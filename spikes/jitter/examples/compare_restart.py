"""Run inside Jitter's crate directory, after building release jitter and edit_latency."""

import json, subprocess as sp, tempfile, sys, statistics
from pathlib import Path

sys.path.insert(0, str(Path("examples/edit_latency").resolve()))
from bench import test_sources, leaf, FLAGS, RUSTC, ROOT, markers, now


def start(w):
    with (w / "frames").open("ab") as f:
        s = sp.Popen(
            [
                ROOT / "target/release/examples/edit_latency",
                ROOT / "target/release/jitter",
                RUSTC,
            ],
            cwd=w,
            stdin=sp.PIPE,
            stdout=sp.PIPE,
            stderr=f,
        )
    line = s.stdout.readline()
    assert line.startswith(b"factory "), line
    assert s.stdout.readline() == b"ready\n"
    return s, int(line.split()[1])


def send(s, m):
    s.stdin.write(m + b"\n")
    s.stdin.flush()
    return s.stdout.readline().strip()


def stop(s):
    s.stdin.close()
    assert s.wait(timeout=10) == 0


with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp)
    (w / "hot").mkdir()
    (w / "manifest.json").write_text(json.dumps(test_sources(10000, 16)[0]))
    (w / "flags.json").write_text(json.dumps(FLAGS))
    (w / "leaf.rs").write_text(leaf(202020))
    host, _ = start(w)
    assert send(host, b"seed") == b"seeded"
    rows = []
    for i in range(14):
        for kind in ["fresh", "resident"] if i % 2 else ["resident", "fresh"]:
            tag = 800000 + 2 * i + int(kind == "fresh")
            off = (w / "frames").stat().st_size
            (w / "leaf.rs").write_text(leaf(tag))
            t = now()
            s, factory = start(w) if kind == "fresh" else (host, 0)
            ready = now() - t
            r = json.loads(send(s, b"prefetch"))
            end = now() - t
            if kind == "fresh":
                stop(s)
            assert (
                r["value"] == tag + 143
                and r["private"] == r["promoted"] == 18
                and r["emits"] == 1
                and r["hits"]
                in (17, 18)  # A prefetch that finishes before demand adds a leaf hit.
            ), r
            data = markers((w / "frames").read_bytes()[off:], t, tag)
            if i >= 2:
                rows.append(
                    dict(
                        kind=kind,
                        tag=tag,
                        factory_ns=factory,
                        ready_ns=ready,
                        exit_response_ns=end,
                        **r,
                        **data,
                    )
                )
    stop(host)
    for kind in ("fresh", "resident"):
        a = [r for r in rows if r["kind"] == kind]
        print(
            kind,
            {
                k: round(statistics.median(r[k] for r in a) / 1e6, 3)
                for k in a[0]
                if k.endswith("_ns")
            },
        )
    Path("restart-results.json").write_text(json.dumps(rows, indent=2))

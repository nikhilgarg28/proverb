"""Exercise idle warming, malformed edits and reverts with the release CLI."""

import tempfile, subprocess, pathlib, select

with tempfile.TemporaryDirectory() as root:
    p = pathlib.Path(root) / "a.jit"
    cache = pathlib.Path(root) / "cache"
    p.write_text("main = call inc\ninc = add 1")
    common = ["./target/release/jitter", "--program", str(p), "--cache", str(cache)]
    proc = subprocess.Popen(
        common + ["--watch"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    try:
        for change, expected in [
            (None, "warmed 2"),
            ("main = call inc\ninc = junk", "watch warming inc"),
            ("main = call inc\ninc = add 2", "warmed 1"),
            ("main = call inc\ninc = add 1", "warmed 1"),
        ]:
            if change:
                p.write_text(change)
            assert select.select([proc.stdout], [], [], 20)[0], "timeout"
            line = proc.stdout.readline().strip()
            print(line)
            assert expected in line, line
        out = subprocess.check_output(
            common + ["--jobs", "2", "--prelink-all", "1", "2"], text=True
        )
        print(out)
        assert "emits: 0" in out and "main(2) = 3" in out
    finally:
        proc.terminate()
        proc.wait()

"""Cross-check the four executable results and the files shown for review."""
from trials import HERE, WORK, Q, proverb, run


def compare(name, expected):
    package = WORK/"inputs"/name
    if name == "packages":
        package = package/"app"
    app = WORK/("compare-" + name)
    proverb("build", package, "--offline", "--backend", "c",
            "--profile", "release", "--emit", "exe", "-o", app)
    source = run(app, ok=False)
    printed = run(Q, "run", "--release", "--locked", "--offline", "--quiet",
                  cwd=WORK/"out"/name, env={"RUSTFLAGS": "-Dwarnings"}, ok=False)
    print(name, "C", source.returncode, "Rust", printed.returncode, flush=True)
    assert source.returncode == printed.returncode == expected, printed.stdout


if __name__ == "__main__":
    for name, expected in [("floats", 7), ("native", 42), ("packages", 13), ("words", 42)]:
        compare(name, expected)
    samples = HERE/"samples"
    for file in samples.rglob("*"):
        if file.is_file() and file.name != "LICENSE":
            assert file.read_bytes() == (WORK/"out"/file.relative_to(samples)).read_bytes(), file
    print("all sample files agree")

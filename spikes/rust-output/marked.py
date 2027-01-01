"""Exercise the supplied marker and the narrower generated helper in isolated runs."""
from trials import HERE, WORK, run
from signal import SIGABRT
import shutil

def probe(variant, opt):
    root = WORK / "markers" / (variant + opt)
    if root.exists():
        shutil.rmtree(root)
    shutil.copytree(HERE / "marked", root)
    if variant == "original":
        shutil.copyfile(root / "src/original.rs", root / "src/testing.rs")
    args = ["rustc", "--edition=2024", "-Dwarnings", "-Cpanic=unwind"]
    if opt == "release":
        args.append("-O")
    run(*args, "--crate-name=dep", "--crate-type=rlib", "dep/src/lib.rs", cwd=root)
    run(*args, "--test", "--extern", "dep=libdep.rlib", "src/lib.rs", "-o", "cases", cwd=root)
    def test(names, expected, marker=""):
        p = run(root/"cases", "--include-ignored", "--nocapture", "--test-threads=1",
                "--exact", *names.split(), cwd=root, ok=False)
        assert p.returncode == expected and marker in p.stdout, (names, p.returncode, p.stdout)
        if expected == 0:
            assert "1 passed" in p.stdout, p.stdout
        print(variant, opt, names, p.returncode, marker, flush=True)
    test("tests::good", 0)
    test("tests::own_assert tests::zlast", 101, "1 passed; 1 failed")
    for name in ("from_crate", "on_thread", "caught", "samefile", "tracked", "after_failed"):
        test("tests::"+name, -SIGABRT)
    test("probes::condition", -SIGABRT)
    test("probes::aborting_callback", -SIGABRT)
    for name in ("callback", "rethrow", "replaced", "outside"):
        test("probes::"+name, 0, name+" x=0")

for version in ("original", "narrow"):
    for profile in ("debug", "release"):
        probe(version, profile)

# Exercise the macro in Cargo's harness with the actual self dev-dependency.
from trials import Q
d = WORK/"markers"/"cargo"
if d.exists():
    shutil.rmtree(d)
shutil.copytree(HERE/"marked", d)
for flags in ([], ["--release"]):
    def cargo(command, *args, unwind=False):
        env = {"RUSTFLAGS": "-Dwarnings"}
        if unwind:
            env.update(CARGO_PROFILE_DEV_PANIC="unwind", CARGO_PROFILE_RELEASE_PANIC="unwind")
        return run(Q, command, "--offline", *flags, *args, cwd=d, env=env, ok=False)
    assert cargo("build").returncode == 0
    p = cargo("build", unwind=True)
    assert p.returncode == 101 and "workspace root" in p.stdout, p.stdout
    p = cargo("test", "--", "--test-threads=1")
    assert p.returncode == 101 and "2 passed; 1 failed" in p.stdout and "tests::zlast ... ok" in p.stdout, p.stdout
    print("Cargo", flags, "build OK, unwind refused, 2 passed; 1 failed, zlast ran")

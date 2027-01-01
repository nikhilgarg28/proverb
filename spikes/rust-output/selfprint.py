"""Compile the originals as both languages. Compare whole files and full u32 results."""
from trials import HERE, Q, WORK, proverb, run, write
import difflib, shutil, sys

ARGS = [0, 1, 7, 42, 255, 2147483649, 4294967295]
BASE = WORK / "self"
RC = ["rustc", "--edition=2024", "-Dwarnings"]

def rust(path, *args):
    # A standalone library has no callers for its private functions.
    run(*RC, "--crate-name", "candidate", path, *args, cwd=path.parent)

def compare(src, dst):
    if src.read_bytes() != dst.read_bytes():
        delta = list(difflib.unified_diff(src.read_text().splitlines(), dst.read_text().splitlines(), n=0))
        raise ValueError("text " + " ".join(delta[2:])[:300])

def one(source):
    original_case = HERE / "candidates" / source.name
    if original_case.exists():
        assert source.read_bytes() == original_case.read_bytes(), source.name
    d = BASE / source.stem
    if d.exists(): shutil.rmtree(d)
    pkg, out = d/"input", d/"out"
    write(pkg/"Proverb.toml", '[package]\nname="candidate"\nversion="0.1.0"\n')
    original = pkg/"src/lib.prvb"
    original.parent.mkdir(exist_ok=True)
    shutil.copyfile(source, original)
    assert source.read_bytes() == original.read_bytes()
    rust(original, "--crate-type=lib", "-Adead_code", "-o", d/"candidate.rlib")
    proverb("check", pkg, "--offline")
    run(Q,"run","--offline","--locked","-q","--",pkg,out)
    printed = out/"src/lib.rs"
    run("rustfmt","--edition","2024",printed)
    compare(source,printed)
    # Keep both launchers outside the compared bytes.
    calls = "".join(f'println!("{{}}", eval({x}));\n' for x in ARGS)
    launcher = d/"run.rs"
    write(launcher,printed.read_text()+f"\nfn main() {{\n{calls}}}\n")
    rust(launcher, "-O", "-Cpanic=abort", "-o", d/"rust-app")
    values = [int(n) for n in run(d/"rust-app").stdout.splitlines()]
    assert len(values)==len(ARGS) and all(0<=v<2**32 for v in values)
    checks = "".join(f"    if eval({x}) != {v} {{ return {i}; }}\n"
                     for i,(x,v) in enumerate(zip(ARGS,values),1))
    c = d/"through-c"
    write(c/"Proverb.toml",(pkg/"Proverb.toml").read_text())
    main = c/"src/main.prvb"
    write(main,source.read_text()+"\nfn main() -> u32 {\n"+checks+"    0\n}\n")
    def execute():
        proverb("build",c,"--offline","--backend","c","--profile","release","-o",d/"c-app")
        return run(d/"c-app",ok=False).returncode
    status = execute()
    if 1 <= status <= len(ARGS):
        raise AssertionError(("mismatch at input", ARGS[status-1]))
    assert status == 0, ("C exited unexpectedly", status)
    if source.stem=="float_bits":
        bad=d/"damaged.rs"
        write(bad,printed.read_text().replace("f.to_bits()", "f as u32"))
        try: compare(source,bad)
        except ValueError: pass
        else: raise AssertionError("damaged bits passed the byte comparison")
        write(launcher,bad.read_text()+f"\nfn main() {{\n{calls}}}\n")
        rust(launcher, "-O", "-o",d/"damaged")
        wrong=[int(n) for n in run(d/"damaged").stdout.splitlines()]
        assert wrong!=values
        write(main, main.read_text().replace(f"eval(1) != {values[1]}",f"eval(1) != {wrong[1]}"))
        assert execute()==2
        print("negative control: bit cast compiled, bytes differed and C rejected input 1",flush=True)
    print(source.stem, "identical", *values, flush=True)

if __name__=="__main__":
    failed=[]
    files = sorted((HERE/"self-print").glob("*.prvb"))
    assert 15 <= len(files) <= 25, len(files)
    unknown = set(sys.argv[1:]) - {f.stem for f in files}
    if unknown: sys.exit(f"unknown files {sorted(unknown)}")
    for f in files:
        if sys.argv[1:] and f.stem not in sys.argv[1:]: continue
        try: one(f)
        except Exception as e:
            print(f.stem,"FAILED",str(e)[-730:],flush=True)
            failed.append(f.stem)
    if failed: sys.exit(f"failed {failed}")

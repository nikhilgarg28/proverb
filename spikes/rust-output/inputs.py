from trials import *
import shutil, sys

SRC=WORK/"inputs"
def prepare(name):
    d=SRC/name
    if d.exists(): shutil.rmtree(d)
    if name=="floats":
        write(d/"Proverb.toml",'[package]\nname = "floats"\nversion = "0.1.0"\n')
        write(d/"src/main.prvb",(HERE/"tests/floats.prvb").read_text())
    else:
        src=HERE.parent/"leveldb-migration/leveldb" if name=="leveldb" else HERE/"tests"/name
        shutil.copytree(src,d,ignore=shutil.ignore_patterns("target"))
    if name=="leveldb":
        for path in d.rglob("*.prvb"):
            write(path,path.read_text().replace("#[derive(Copy, Discard)]","#[derive(Copy)]"))
    if name=="native":
        run("cc","-c","src/answer.c","-o","answer.o",cwd=d)
        run("ar","rcs","libanswer.a","answer.o",cwd=d)
    if name=="packages": d=d/"app"
    p=proverb("check",d,"--offline",ok=False)
    print(name,p.returncode,brief(p.stdout).split("on by default")[-1].strip()[:1000],flush=True)
    if p.returncode: return False
    if name=="packages":
        p=proverb("test","--manifest-path",d/"Proverb.toml","--offline","--aot","--","--require-match",ok=False)
        print("source tests",p.returncode,p.stdout[-530:])
        if p.returncode: return False
    return True

CASES=["words","proof","packages","native","floats","leveldb"]
if __name__=="__main__": sys.exit(not all([prepare(n) for n in sys.argv[1:] or CASES]))

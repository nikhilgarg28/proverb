"""Measure the stripped application, then pack independent Proverb objects with Rust."""
from trials import *
from c_matrix import RIGHTS
import shutil, random, time, statistics, sys

BASE=WORK/"runtime"
def package(name,kind,n):
    d=BASE/name
    if d.exists(): shutil.rmtree(d)
    manifest=f'[package]\nname = "{name}"\nversion = "0.1.0"\n'
    body=f"fn answer() -> u32 {{ {n} }}\n"
    if kind!="plain":
        manifest+='[dependencies.rust]\nhelpers = { path = "helpers" }\n'
        write(d/"helpers/Cargo.toml",'[package]\nname = "helpers"\nversion = "0.1.0"\nedition = "2024"\n')
        code={"tiny":f'#![no_std]\npub fn answer() -> u32 {{ {n} }}',
              "std":f'pub fn answer() -> u32 {{ std::hint::black_box(std::thread::current()); {n} }}'}[kind]
        write(d/"helpers/src/lib.rs",code+"\n")
        body="use rust::helpers::answer;\n"
    write(d/"Proverb.toml",manifest)
    write(d/"src/main.prvb", RIGHTS+body+f"""
pub extern fn value_{name}() -> u32 needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock) {{ answer() }}
fn main() -> u32 needs(Abort, Heap, Globals, Spawn, Deadlock) {{
    if value_{name}() == {n} {{ 0 }} else {{ 1 }}
}}
""")
    return d

def build(d,backend,kind,out):
    proverb("build", d, "--offline", "--backend", backend, "--profile", "release", "--emit",kind,"-o",out)

def bench():
    apps={}
    for kind in ("plain","tiny","std"):
        d=package("bench",kind,42)
        for backend in ("c","llvm"):
            key=backend+"-"+kind
            exe=BASE/key
            build(d,backend,"exe",exe)
            data=run("nm",exe).stdout
            rust=[l for l in data.splitlines() if "rust_" in l or "3std" in l]
            deps=run("otool","-L",exe).stdout
            run("strip",exe)
            run(exe)
            print(key,exe.stat().st_size,"bytes",len(rust),"Rust/std symbol matches before strip",rust[:1],deps,flush=True)
            apps[key]=exe
    rng=random.Random(248)
    rows={name:[] for name in apps}
    order=list(apps)
    for i in range(110):
        rng.shuffle(order)
        for name in order:
            start=time.perf_counter_ns()
            subprocess.run([str(apps[name])],check=True)
            if i>=10: rows[name].append((time.perf_counter_ns()-start)/1000)
    for k,row in rows.items():
        print(k,"us median",round(statistics.median(row)), "p10/p90",round(sorted(row)[9]),round(sorted(row)[89]))
    write(BASE/"times.json",__import__("json").dumps(rows))

def pair():
    # Same Rust name, different contracts, two disjoint Proverb C symbols.
    flags=[]
    for name,n in (("left",11),("right",22)):
        d=package(name,"std",n)
        build(d,"c","obj",d/"program.o")
        build(d,"c","header",BASE/(name+".h"))
        shim=next(d.rglob("libproverb_rust_shim.a"))
        link=next(d.rglob("native.txt")).read_text().split()
        assert not flags or link==flags
        flags=link
        run("libtool","-static","-o",BASE/(name+".a"),d/"program.o",shim)
        print(name,run("nm","-u",d/"program.o").stdout[:550])
    write(BASE/"host.c",'''#include <stdio.h>
#include "left.h"
#include "right.h"
int main(void) {
    unsigned x = value_left(), y = value_right();
    printf("%u %u\\n",x,y);
    return x!=11 || y!=22;
}
''')
    host(flags)

def host(flags):
    for args in (["left.a"],["right.a"],["left.a","right.a"],["right.a","left.a"],["-Wl,-all_load","left.a","right.a"]):
        code=(BASE/"host.c").read_text()
        if len(args)==1:
            code=code.replace("value_right()","22") if args[0]=="left.a" else code.replace("value_left()","11")
        write(BASE/"call.c",code)
        p=run("cc","call.c",*args,*flags,"-Wl,-map,link.map","-o","host",cwd=BASE,ok=False)
        print(args,p.returncode,p.stdout[:570])
        if not p.returncode:
            r=run(BASE/"host",ok=False)
            print("host",r.returncode,r.stdout)
            symbols=run("nm",BASE/"host").stdout
            print([l for l in symbols.splitlines() if "rs1_answer" in l or "rust_begin_unwind" in l or l.endswith("rust_alloc")][:8])
            print([l for l in (BASE/"link.map").read_text(errors="replace").splitlines() if "rs1_answer" in l][:2])

if __name__=="__main__":
    if "pair" in sys.argv: pair()
    else: bench()

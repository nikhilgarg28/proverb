"""Linux. Run inside a scratch directory, with the Proverb checkout available."""
from pathlib import Path
import argparse, csv, hashlib, json, os, random, resource, shutil, subprocess, tempfile, time

PORT = "194a00e22ac79c5fb4e87964b806d48025718ac2"
SUB = "spikes/leveldb-migration/leveldb"
HERE = Path.cwd()
def prepare(repo):
    ls = subprocess.check_output(["git","-C",repo,"ls-tree","-r","--name-only",PORT,SUB], text=True)
    ports = {}
    for f in ls.splitlines():
        if not f.endswith(".prvb") and not f.endswith("Proverb.toml"):
            continue
        text = subprocess.check_output(["git","-C",repo,"show",PORT+":"+f],text=True)
        ports[f[len(SUB)+1:]] = text.replace("pub extern fn ", "pub fn ").replace("pub extern struct ", "pub struct ")
    assert sum(bool(line.strip()) for f,s in ports.items() if "/" in f for line in s.splitlines()) == 758
    return ports

def write_port(root, copies, ports):
    (root/"Proverb.toml").write_text(ports["Proverb.toml"])
    entry = ports["leveldb.prvb"]
    if copies > 1:
        entry = "".join(f"pub mod v{i:02} {{\n{entry}}}\n" for i in range(copies))
    (root/"leveldb.prvb").write_text(entry)
    for i in range(copies):
        child = f"v{i:02}"
        for name,s in ports.items():
            if "/" not in name:
                continue
            f = root / child / name if copies>1 else root / name
            f.parent.mkdir(exist_ok=True,parents=True)
            f.write_text(s.replace("crate::", f"crate::{child}::") if copies>1 else s)

def cpu():
    c=resource.getrusage(resource.RUSAGE_CHILDREN)
    return c.ru_utime+c.ru_stime

def run(exe, path, target, n, it, meter, ports, cpus):
    tag = f"{target}-{n}-{it}"
    env = os.environ.copy()
    env.pop("PROVERB_METER",None)
    env["PROVERB_SYSROOT"]=str(path/"sysroot")
    env["PROVERB_CACHE_DIR"]=str(path/"usercache")
    if meter:
        env["PROVERB_METER"] = str(path/(tag+".tsv"))
    pin=sorted(cpus)[:n]
    def before():
        os.sched_setaffinity(0,pin)
    with tempfile.TemporaryDirectory(dir=path) as t:
        root = Path(t)
        row = dict(tag=tag,target=target,cores=n,iteration=it)
        cmd = [str(exe)]
        if target=="std":
            env["PROVERB_SYSROOT"] = str(root/"sysroot")
            cmd += ["std","build"]
        else:
            write_port(root, int(target[2:]), ports)
            cmd += ["build",str(root),"--profile","dev","--threads",str(n),
                    "--backend","cranelift","--emit","obj","-o",str(root/"out.o"),
                    "--timings-json",str(path/(tag+".json"))]
        c0=cpu()
        t0=time.monotonic()
        p=subprocess.Popen(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                           preexec_fn=before,text=True)
        if target=="std" and not meter:
            # The first completed image in the stock command is 64-bit little endian.
            # Take a process CPU reading at its publication, before the next target.
            first=p.stderr.readline()
            elapsed=time.monotonic()-t0
            if not first.startswith("Built ") or "std-64-le" not in first:
                raise RuntimeError(first+p.stderr.read()[:1000])
            used=time.clock_gettime(((~p.pid) << 3) | 2)  # Linux MAKE_PROCESS_CPUCLOCK(pid, CPUCLOCK_SCHED)
            p.terminate()
            p.wait()
        else:
            log=p.communicate()[1]
            elapsed=time.monotonic()-t0
            used=cpu()-c0
            if p.returncode:
                raise RuntimeError(log[:2400])
            if meter:
                row["meter_cpu_ms"]=float(log.split("CPU_NS ")[1].splitlines()[0])/1e6
        if target=="std":
            image=root/"sysroot"/"std-64-le.core"
            assert image.exists()
            if not (path/"sysroot"/image.name).exists():
                (path/"sysroot").mkdir(exist_ok=True)
                shutil.copy2(image,path/"sysroot"/image.name)
        else:
            rep=json.loads((path/(tag+".json")).read_text())
            stages={s['stage']:s for s in rep['stages']}
            for k in ['typed-body','native-functions','parse-files']:
                assert stages[k]['reused']==0,(k,stages[k])
                row[k]=stages[k]['recomputed']
            row["driver_ms"]=rep["total_ms"]
            row["object_bytes"]=(root/"out.o").stat().st_size
        row.update(cpu_ms=1000*used,wall_ms=1000*elapsed)
        print(tag,round(1000*used,2),round(1000*elapsed,2),flush=True)
        with (path/"runs.jsonl").open("a") as f:
            f.write(json.dumps(row)+"\n")

def main():
    a=argparse.ArgumentParser()
    a.add_argument("repo",type=Path)
    a.add_argument("exe",type=Path)
    a.add_argument("out",type=Path)
    a.add_argument("--meter",action="store_true")
    a.add_argument("--cores",type=int,nargs="+",default=[1,2,4])
    a.add_argument("--rounds",type=int,default=3)
    a.add_argument("--targets",nargs="+",default=["std","db1","db60"])
    opt=a.parse_args()
    ports=prepare(opt.repo)
    out=opt.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    cpus=os.sched_getaffinity(0)
    rng=random.Random(929)
    for i in range(opt.rounds):
        cases=[(t,n) for t in opt.targets for n in opt.cores]
        rng.shuffle(cases)
        if i==0 and "std" in opt.targets:
            cases.sort(key=lambda x:x!=("std",opt.cores[0]))
        for t,n in cases:
            assert n<=len(cpus)
            run(opt.exe.resolve(),out,t,n,i,opt.meter,ports,cpus)
if __name__=="__main__":
    main()


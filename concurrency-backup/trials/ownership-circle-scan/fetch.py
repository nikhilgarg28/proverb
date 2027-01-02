import subprocess, json, sys, os
from concurrent.futures import ThreadPoolExecutor
def idx(n):
    n=n.lower()
    return f"3/{n[0]}/{n}" if len(n)==3 else (f"{len(n)}/{n}" if len(n)<3 else f"{n[:2]}/{n[2:4]}/{n}")
def get(n):
    d=f"/tmp/scan/crates/{n}"
    if os.path.isdir(d) and os.listdir(d): return n,"have"
    r=subprocess.run(["curl","-sSf","--max-time","40",f"https://index.crates.io/{idx(n)}"],capture_output=True,text=True)
    if r.returncode: return n,"index "+r.stderr.strip()[:80]
    vs=[json.loads(l) for l in r.stdout.splitlines()]
    vs=[v for v in vs if not v["yanked"]]
    st=[v for v in vs if "-" not in v["vers"]] or vs
    v=st[-1]["vers"]
    os.makedirs(d,exist_ok=True)
    f=f"/tmp/scan/{n}.crate"
    r=subprocess.run(["curl","-sSfL","--max-time","90","-o",f,f"https://static.crates.io/crates/{n}/{n}-{v}.crate"],capture_output=True,text=True)
    if r.returncode: return n,"dl "+r.stderr.strip()[:80]
    subprocess.run(["tar","xzf",f,"-C",d,"--no-same-owner"],check=False); os.remove(f)
    return n,v
with ThreadPoolExecutor(8) as p:
    for n,s in p.map(get,open("/tmp/scan/names.txt").read().split()): print(n,s)

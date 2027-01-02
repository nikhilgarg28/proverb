import subprocess,json,os,shutil,sys
P=os.environ["PROVERB"]
PRE={0:"fn once() -> u32 { 1u32.wrapping_add(1u32) }\n",1:"use std::macros::Expr;\nmacro fn st(x: Expr<u32>) -> Expr<u32> { `$x.wrapping_add(1u32)` }\nfn once() -> u32 { st!(1u32) }\n",2:"use std::logical::{PartialEquiv, Equiv};\n#[derive(PartialEq, Eq, Model(derive(PartialEquiv, Equiv)))]\nstruct P { x: u32 }\nfn once() -> u32 { let p = P { x: 2u32 }; if p == p { 1u32 } else { 0u32 } }\n",3:"trait Count { fn count(&self) -> u32; }\nuniversal impl<T> Count for T { fn count(&self) -> u32 { 43u32 } }\nfn once() -> u32 { 5u32.count() }\n"}
def go(mac):
    d=f"/tmp/perf/live{mac}"; shutil.rmtree(d,ignore_errors=True); os.makedirs(d+"/src")
    open(d+"/Proverb.toml","w").write('[package]\nname = "app"\n')
    n=3000
    def src(i):
        s=PRE[mac]
        s+="".join(f"fn f{k}() -> u32 {{ {k}u32 }}\n" for k in range(n))
        # edit adds a function each time (declaration edit); even = body edit
        s+="".join(f"fn extra{k}() -> u32 {{ 1u32 }}\n" for k in range(i//2+1))
        s+=f"fn leaf() -> u32 {{ {100+i%2}u32 }}\n#[test] fn report() -> Result<(),u32> {{ Err(leaf()) }}\n"
        return s
    f=d+"/src/lib.prvb"; open(f,"w").write(src(0))
    env=dict(os.environ,PROVERB_KV_DIR=d+"/kv",PROVERB_DAEMON_IDLE="0",PROVERB_CACHE_DIR=d+"/c")
    p=subprocess.Popen([P,"test","--session","--timings","-j","4","--jit","report"],cwd=d,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=open(d+"/err","w"),text=True,env=env)
    for i in range(11):
        t=src(min(i,8))
        if i>=9: t=t.replace("43u32","44u32").replace("wrapping_add(1u32)` }","wrapping_add(2u32)` }") if i==9 else t+"struct Z { a: u32 }\nimpl Z { fn z(&self) -> u32 { 1u32 } }\n"
        open(f,"w").write(t); print("run",file=p.stdin,flush=True)
        while True:
            l=p.stdout.readline()
            if not l: print("dead",open(d+"/err").read()[-800:]); return
            e=json.loads(l)
            if e.get("event")=="revision-complete": break
        kind="start" if i==0 else ("edit macro/universal body" if i==9 else "add struct+impl" if i==10 else "body" if i%2 else "add fn")
        vis=[s.get("visited") for s in e["stages"] if s["stage"]=="resident-bodies"]
        print(["plain","macro","derive","universal"][mac],kind,"wall ms",round(e["wall_ns"][-1][1]/1e6,1),"visited",vis)
    p.stdin.close(); p.wait()
[go(m) for m in (0,2)]

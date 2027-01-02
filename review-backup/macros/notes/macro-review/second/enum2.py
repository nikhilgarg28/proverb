USER = """use std::macros::{Enum, Impl, Arms, Expr, Stmts, Var};
trait Same { fn same(&self, o: &Self) -> bool; }
impl Same for u32 { fn same(&self, o: &Self) -> bool { self == o } }
macro fn same_enum<S>(e: Enum<S>) -> Impl<S: Same> {
    let other: Var<S> = Var::new("other");
    let mut arms: Arms = ``;
    for v in e.variants {
        let a = v.bind();
        let mut rhs: Arms = ``;
        for w in e.variants {
            let b = w.bind();
            if v.name == w.name { rhs += `$(b.pat) => true,`; } else { rhs += `$(b.pat) => false,`; }
        }
        arms += `$(a.pat) => match $other { $rhs },`;
    }
    `impl Same for S { fn same(&self, $other: &Self) -> bool { match self { $arms } } }`
}
"""
import subprocess,os,time,sys
P=os.environ["PROVERB"]
def t(n,kind):
    d="/tmp/enum%s%d"%(kind,n); os.makedirs(d,exist_ok=True); f=d+"/a.prvb"
    vs="".join(f"  V{i}(u32),\n" for i in range(n))
    der={"none":"","Clone":"#[derive(Clone)]\n","Eq":"#[derive(PartialEq, Eq, Model(derive(PartialEquiv, Equiv)))]\n","Structural":"#[derive(PartialEq, Eq, Structural, Model(derive(PartialEquiv, Equiv)))]\n","User":"derive Same using same_enum;\n#[derive(Same)]\n"}[kind]
    if kind=="User": PRE=USER
    else: PRE=""
    open(f,"w").write(PRE+("use std::logical::{PartialEquiv, Equiv};\n" if kind in ("Eq","Structural") else "")+der+"enum E {\n"+vs+"}\nfn main() {}\n")
    b=[]
    for r in range(2):
        env=dict(os.environ,PROVERB_DAEMON_IDLE="0",PROVERB_CACHE_DIR=d+"/c%d"%r,PROVERB_KV_DIR=d+"/k%d"%r)
        s=time.time()
        try: p=subprocess.run([P,"check",f],capture_output=True,text=True,env=env,timeout=180); rc=p.returncode; msg=(p.stderr+p.stdout)
        except subprocess.TimeoutExpired: rc="timeout"; msg=""
        b.append(time.time()-s)
    print(kind,n,rc,round(min(b),2),"s",next((l for l in msg.splitlines() if "error" in l),"")[:160],flush=True)
for n in (10,40,60,100,200):
    for k in ("Eq","Structural","Clone","User"): t(n,k)

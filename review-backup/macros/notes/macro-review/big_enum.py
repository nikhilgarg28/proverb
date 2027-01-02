import subprocess,os,time,sys
P=os.environ["PROVERB"]
def t(n,kind):
    d="/tmp/enum%s%d"%(kind,n); os.makedirs(d,exist_ok=True); f=d+"/a.prvb"
    vs="".join(f"  V{i}(u32),\n" for i in range(n))
    der={"none":"","Clone":"#[derive(Clone)]\n","Eq":"#[derive(PartialEq, Eq, Model(derive(PartialEquiv, Equiv)))]\n","Structural":"#[derive(PartialEq, Eq, Structural, Model(derive(PartialEquiv, Equiv)))]\n"}[kind]
    open(f,"w").write(("use std::logical::{PartialEquiv, Equiv};\n" if kind in ("Eq","Structural") else "")+der+"enum E {\n"+vs+"}\nfn main() {}\n")
    b=[]
    for r in range(2):
        env=dict(os.environ,PROVERB_DAEMON_IDLE="0",PROVERB_CACHE_DIR=d+"/c%d"%r,PROVERB_KV_DIR=d+"/k%d"%r)
        s=time.time()
        try: p=subprocess.run([P,"check",f],capture_output=True,text=True,env=env,timeout=180); rc=p.returncode; msg=(p.stderr+p.stdout)
        except subprocess.TimeoutExpired: rc="timeout"; msg=""
        b.append(time.time()-s)
    print(kind,n,rc,round(min(b),2),"s",next((l for l in msg.splitlines() if "error" in l),"")[:160],flush=True)
for n in (10,25,50,100,200):
    for k in ("none","Clone","Eq","Structural"): t(n,k)

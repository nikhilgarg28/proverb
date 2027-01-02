import json,os,subprocess,sys,tempfile
P=sys.argv[1]; d="../litmus-packages/spare-values"
for f in sorted(os.listdir(d)):
    j=json.load(open(f"{d}/{f}")); t=tempfile.mkdtemp(dir=os.environ['S'])
    for n,c in j["files"].items():
        os.makedirs(os.path.dirname(f"{t}/{n}"),exist_ok=True); open(f"{t}/{n}","w").write(c)
    r=subprocess.run([P,"run" if "accept" in f else "check"],cwd=f"{t}/{j['entry']}",capture_output=True,text=True,env={**os.environ,"PROVERB_NO_DAEMON":"1"})
    ok=(r.returncode==0) if "accept" in f else (r.returncode!=0 and j["error"]["contains"] in r.stderr+r.stdout)
    if not ok: print(f,r.returncode,(r.stderr+r.stdout)[:700])

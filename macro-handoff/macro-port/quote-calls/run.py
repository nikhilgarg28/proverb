"""Check original, migrated and paired programs under one compiler."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json, hashlib, os, re, subprocess, sys, tempfile, collections, threading
here = Path(__file__).resolve().parent
scratch = here.parents[1]/"scratch"
logs = scratch/"macro-jit"
original = scratch/"macro-design/litmus-packages/macros"
updated = scratch/"macro-baseline/litmus-packages/macros"
if (here/"original").is_dir():
    original=here/"original"
    updated=here/"current"
repairs = here/"repairs"
def sha(b):
    return hashlib.sha256(b).hexdigest()
def source(case):
    return json.loads(case.read_bytes())
def parse_errors(text,entry,files):
    errors=[]
    for block in re.split(r"(?m)^(?=(?:error|warning)\[)",text):
        if not block.startswith("error["):continue
        header=re.match(r"error\[(P\d+)\]: (.*)\n\s*--> (?:<package>/)?(.+?):(\d+):(\d+)",block)
        if not header:raise ValueError(block[:350])
        code,title,path,line,col=header.groups()
        if path not in files and entry+"/"+path in files:path=entry+"/"+path
        label=" ".join(x.rsplit("^",1)[1].strip() for x in block.splitlines() if re.match(r"^\s*\|\s*\^",x))
        errors.append(dict(code=code,title=title,path=path,line=int(line),col=int(col),label=label))
    return errors
def execute(entry, files, driver, sysroot, key):
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory).resolve()
        for name,text in files.items():
            dst=(root/name).resolve()
            if not dst.is_relative_to(root): raise ValueError(name)
            dst.parent.mkdir(parents=True,exist_ok=True)
            dst.write_text(text)
        cwd=(root/entry).resolve()
        assert cwd.is_relative_to(root)
        cmd=[driver,"check","--threads","1"]
        if not (cwd/"Proverb.toml").is_file():
            assert (cwd/"main.prvb").is_file()
            cmd.append("main.prvb")
        env=dict(os.environ,PROVERB_SYSROOT=str(sysroot),PROVERB_DAEMON_IDLE="0",PROVERB_CACHE_DIR=str(root/"cache"),PROVERB_KV_DIR=str(root/"kv"))
        proc=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True,timeout=120)
        text=(proc.stderr+proc.stdout).replace(str(root),"<package>")
        errors=parse_errors(text,entry,files)
        if proc.returncode not in (0,1) or (proc.returncode==1)!=bool(errors) or any(e["code"] in ("P0906","P0907") for e in errors):
            raise ValueError((proc.returncode,text[-750:]))
        return dict(key=key,errors=errors,exit=proc.returncode,diagnostic="\n".join(t.rstrip() for t in re.split(r"(?m)^(?=(?:error|warning)\[)",text) if t.startswith("error[")))
def run():
    if not __debug__:
        raise SystemExit("Run without -O. This replay requires assertions.")
    if not set(sys.argv[1:]) & {"original","current","repairs"}:
        raise SystemExit("Usage: run.py original current repairs [--fresh]")
    driver=Path(os.environ.get("BASELINE_DRIVER",logs/"fx-jit")).resolve()
    rev=os.environ["BASELINE_REVISION"] if "BASELINE_DRIVER" in os.environ else (logs/"fx-revision").read_text().strip()
    sysroot=Path(os.environ["BASELINE_SYSROOT"]).resolve() if "BASELINE_DRIVER" in os.environ else logs/"fx-root"
    assert (sysroot/"std-64-le.core").stat().st_size>0
    identity=sha(driver.read_bytes())+sha((sysroot/"std-64-le.core").read_bytes())
    cache=here/"runs"
    cache.mkdir(exist_ok=True)
    def one(file):
        case=source(file)
        key=sha((identity+json.dumps([case["entry"],case["files"]],sort_keys=True)).encode())
        path=cache/(key+".json")
        if path.exists() and '--fresh' not in sys.argv:result=source(path)
        else:
            try:result=execute(case["entry"],case["files"],driver,sysroot,key)
            except Exception:
                print("failed",file,flush=True)
                raise
            tmp=path.with_suffix("."+str(os.getpid())+"."+str(threading.get_ident())+".tmp")
            tmp.write_text(json.dumps(result))
            tmp.replace(path)
        assert result["key"]==key
        return dict(package=file.name,sha256=sha(file.read_bytes()),revision=rev,identity=identity,**result)
    for group in (s for s in sys.argv[1:] if s!='--fresh'):
        folder={"original":original,"current":updated,"repairs":repairs}[group]
        files=sorted(folder.glob("*.json"))
        assert len(files)==(127 if group=="repairs" else 204),len(files)
        out=here/(group+".jsonl")
        with ThreadPoolExecutor(max_workers=4) as workers,out.with_suffix(".tmp").open("w") as f:
            counts=collections.Counter()
            for i,row in enumerate(workers.map(one,files),1):
                print(json.dumps(row),file=f,flush=True)
                counts[row["exit"]]+=1
                if i%25==0 or i==len(files):print(group,i,counts,flush=True)
        out.with_suffix(".tmp").replace(out)
if __name__=="__main__":run()

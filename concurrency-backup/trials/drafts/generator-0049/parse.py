import json,glob,subprocess,concurrent.futures as c,os
P='/home/user/proverb/compiler/target/debug/proverb'
def f(x):
    n=os.path.basename(x)[:-5]; q=f'/tmp/parse49/{n}.prvb'; open(q,'w').write(json.load(open(x))['files']['app/main.prvb'])
    r=subprocess.run([P,'run',q],capture_output=True,text=True,timeout=60); o=r.stdout+r.stderr
    return n,[l for l in o.splitlines() if l.startswith('error[P00') or 'expected' in l and 'error' in l][:2]
with c.ThreadPoolExecutor(4) as e:
    for n,o in e.map(f,sorted(glob.glob('litmus-packages/permission-modes/*.json')+glob.glob('litmus-packages/drop-contracts/*.json'))):
        if o: print(n,o)

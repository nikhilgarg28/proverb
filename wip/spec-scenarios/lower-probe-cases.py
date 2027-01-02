import json,glob,re,subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor
P='/tmp/tcru/release/proverb'
def strip(src):
    m=re.search(r'\bimpl mod m \{',src)
    out=[]
    parts=[src[:m.start()],src[m.start():]] if m else [src]
    def fns(t):  # drop functions holding '...' from the spec part
        r='';i=0
        for f in re.finditer(r'(?m)^    (?:#\[probe\]\n    )?(?:pub )?(?:logic )?fn \w+[^\n]*\{\n(?:.*\n)*?    \}\n|^    (?:pub )?(?:logic )?fn [^\n]*\}\n',t):
            if '...' in f[0]:
                r+=t[i:f.start()]
                if 'pub' in f[0]: r+=re.sub(r' \{[\s\S]*$',';\n',f[0])
                i=f.end()
        return r+t[i:]
    if m: parts[0]=fns(parts[0])
    return ''.join(parts).replace('#[probe]\n','').replace('    #[probe]','')
def run(f):
    d=json.load(open(f)); n=os.path.basename(f)[:-5]; w=f'/tmp/w/pc/{n}'; os.makedirs(w+'/src',exist_ok=True)
    open(w+'/Proverb.toml','w').write('[package]\nname = "app"\n'); open(w+'/src/lib.prvb','w').write(strip(d['files']['app/src/lib.prvb']))
    r=subprocess.run([P,'check','--lib','--manifest-path',w+'/Proverb.toml'],capture_output=True,text=True)
    t=r.stdout+r.stderr
    return f"{n:44} exit {r.returncode} "+' / '.join(l for l in t.splitlines() if l.startswith('error'))[:150]
with ThreadPoolExecutor(4) as e: print('\n'.join(e.map(run,sorted(glob.glob('/home/user/proverb/litmus-packages/probes/*.json')))))

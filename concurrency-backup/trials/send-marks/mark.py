import re,subprocess,sys,glob,os,json
P='/home/user/m2b/compiler/target/debug/proverb'
def tree(f):
    out=subprocess.run([P,'parse','--tree',f],capture_output=True,text=True)
    if out.returncode: raise SystemExit(f+out.stderr)
    src=open(f).read(); root=None; stack=[]; pos=0
    for line in out.stdout.splitlines():
        m=re.match(r'( *)(\w+)(?: (".*"))?$',line)
        d=len(m[1])//2; n={'k':m[2],'c':[],'s':None,'e':None,'t':None}
        if m[3]:
            t=json.loads(m[3]) if '\\u{' not in m[3] else None
            while True:
                w=re.compile(r'\s+|//[^\n]*|/\*.*?\*/',re.S).match(src,pos)
                if not w: break
                if src.startswith(t,pos): break
                pos=w.end()
            assert src.startswith(t,pos),(f,pos,t,src[pos:pos+40])
            n['t']=t;n['s']=pos;pos+=len(t);n['e']=pos
        stack=stack[:d]
        if stack: stack[-1]['c'].append(n)
        else: root=n
        stack.append(n)
    return src,root
def first(n):
    if n['s'] is not None: return n['s']
    return min(first(c) for c in n['c'])
def toks(n):
    if n['t'] is not None: return [n['t']]
    return [t for c in n['c'] for t in toks(c)]
def walk(n,up=()):
    yield n,up
    for c in n['c']: yield from walk(c,up+(n,))
def child(n,k): return next((c for c in n['c'] if c['k']==k),None)
files=sys.argv[2:]; trees={f:tree(f) for f in files}
traits=set()
for f in glob.glob('/home/user/m2b/std/**/*.prvb',recursive=True)+glob.glob('/home/user/m2b/foundation/**/*.prvb',recursive=True):
    traits|=set(re.findall(r'\btrait (\w+)',open(f).read()))
traits|={'Copy','Logical','Discard','Drop','Send'}
unknown={}
total=0
for f,(src,root) in trees.items():
    ins=[]
    for n,up in walk(root):
        if n['k'] not in('GenericParam','TraitItem','TypeItem'): continue
        if n['k']=='TypeItem' and (child(n,'Eq') or not any(u['k']=='TraitItem' for u in up)): continue
        b=child(n,'Bounds')
        if b is None:
            g=child(n,'Generics') if n['k']!='GenericParam' else None
            last=g or child(n,'Ident')
            e=last
            while e['e'] is None: e=e['c'][-1]
            ins.append((e['e'],': ?Send')); continue
        names=[]
        for x in b['c']:
            if x['k']=='Bound':
                t=toks(x); q=t[0]=='?'; t=t[1:] if q else t
                path=[]
                for w in t:
                    if w in('<','('): break
                    path.append(w)
                names.append((q,path[-1] if path else '?',x))
        if any(a=='Send' for _,a,_ in names): continue
        bad=[a for q,a,_ in names if not q and a not in traits]
        if bad and n['k']=='GenericParam':
            unknown.setdefault(' '.join(bad),[]).append(f); continue
        dis=[x for q,a,x in names if q and a=='Discard']
        if dis:
            e=dis[0]
            while e['e'] is None: e=e['c'][-1]
            ins.append((e['e'],' + ?Send'))
        else: ins.append((first(b),'?Send + '))
    total+=len(ins)
    if sys.argv[1]=='write':
        for p,t in sorted(ins,reverse=True): src=src[:p]+t+src[p:]
        open(f,'w').write(src)
print(total,{k:(len(v),sorted(set(v))[:2]) for k,v in unknown.items()})

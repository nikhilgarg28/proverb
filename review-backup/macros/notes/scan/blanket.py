import re,os,sys,glob,collections,json
LIB=sys.argv[1]; REG=glob.glob(os.path.expanduser('~/.cargo/registry/src/*/'))[0]
TOK=re.compile(r"""\s+|//[^\n]*|/\*.*?\*/|r(\#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?'(?:\\.[^']*|[^'\\])'|'[A-Za-z_]\w*|\$?[A-Za-z_]\w*|\d[\w.]*|->|=>|::|\.\.|&&|.""",re.S)
def toks(s):
    out=[]
    for m in TOK.finditer(s):
        t=m.group(0)
        if t.isspace() or t.startswith('//') or t.startswith('/*'): continue
        if t[0] in '"' or t[:2] in('b"','r"','r#') : t='"s"'
        if t=='&&': out+=['&','&']; continue
        out.append(t)
    return out
OPEN={'(':')','[':']','{':'}'}
def match(ts,i):  # skip balanced group ( [ {
    d=0
    while i<len(ts):
        if ts[i] in OPEN: d+=1
        elif ts[i] in ')]}': 
            d-=1
            if d==0: return i+1
        i+=1
    return i
def angle(ts,i): # ts[i]=='<'; return index after matching >
    d=0
    while i<len(ts):
        t=ts[i]
        if t=='<': d+=1
        elif t=='>':
            d-=1
            if d==0: return i+1
        elif t in OPEN: i=match(ts,i); continue
        i+=1
    return i
def split(ts,sep=','):
    out=[];cur=[];i=0
    while i<len(ts):
        t=ts[i]
        if t=='<': j=angle(ts,i); cur+=ts[i:j]; i=j; continue
        if t in OPEN: j=match(ts,i); cur+=ts[i:j]; i=j; continue
        if t==sep: out.append(cur);cur=[]
        else: cur.append(t)
        i+=1
    if cur: out.append(cur)
    return out
fresh=[0]
def wild(): fresh[0]+=1; return ('v','?%d'%fresh[0])
def ty(ts,params):
    ts=[t for t in ts]
    while ts and ts[0].startswith("'") : ts=ts[1:]
    if not ts: return wild()
    t=ts[0]
    if t=='&' :
        r=ts[1:]
        while r and r[0].startswith("'"): r=r[1:]
        if r and r[0]=='mut': return ('c','&mut',[ty(r[1:],params)])
        return ('c','&',[ty(r,params)])
    if t=='*': return ('c','*'+(ts[1] if len(ts)>1 else ''),[ty(ts[2:],params)])
    if t=='!': return ('c','!',[])
    if t=='(':
        ps=split(ts[1:match(ts,0)-1])
        inner=ts[1:match(ts,0)-1]
        if len(ps)==1 and inner and inner[-1]!=',': return ty(ps[0],params)
        return ('c','tuple%d'%len(ps),[ty(p,params) for p in ps])
    if t=='[':
        inner=ts[1:match(ts,0)-1]; ps=split(inner,';')
        return ('c','array' if len(ps)>1 else 'slice',[ty(ps[0],params)])
    if t=='<': return wild()
    if t in('dyn','impl'): 
        return ('c','dyn '+' '.join(ts[1:]),[])
    if t in('fn','unsafe','extern','for'): return ('c','fn '+str(ts.count(',')),[])
    # path
    i=0;last=None;args=[];pre=[]
    first=True
    while i<len(ts):
        if ts[i]=='::': i+=1; continue
        if ts[i]=='<':
            j=angle(ts,i); args=split(ts[i+1:j-1]); i=j; continue
        if ts[i]=='(' : # Fn(A)->B
            j=match(ts,i); args=[ts[i:j]]; i=j; continue
        if ts[i]=='->': break
        if last is not None and last in params: return wild() # T::Item
        if last is not None: pre.append(last)
        last=ts[i]; i+=1
    if last in params and not args:
        return ('v',last)
    a=[]
    for x in args:
        if x and x[0].startswith("'"): continue
        if '=' in x: continue
        a.append(('c',' '.join(x),[]) if x and (x[0]=='{' or x[0][0].isdigit() or x[0] in('true','false')) else ty(x,params))
    pre=[p for p in pre if p not in('crate','self','super','core','std','alloc')]
    return ('c','::'.join(pre+[last]),a)
def parse_impl(ts,i):
    # ts[i]=='impl'
    j=i+1; params={}; bounds=collections.defaultdict(list)
    consts=set()
    if j<len(ts) and ts[j]=='<':
        k=angle(ts,j)
        for p in split(ts[j+1:k-1]):
            while p and p[0]=='#': p=p[match(p,1):]
            if not p or p[0].startswith("'"): continue
            if p[0]=='const': params[p[1]]=1; consts.add(p[1]); continue
            params[p[0]]=1
            if ':' in p: bounds[p[0]]+=p[p.index(':')+1:]+['+']
        j=k
    if j<len(ts) and ts[j]=='const': j+=1
    s=j; w=None; f=None
    while j<len(ts):
        t=ts[j]
        if t=='<': j=angle(ts,j); continue
        if t=='{' or t==';': break
        if t in '([' : j=match(ts,j); continue
        if t in(')','}',']','=>') or (w is None and t in(',','=')): return None
        if t=='for' and f is None and not(j+1<len(ts) and ts[j+1]=='<'): f=j
        if t=='where' and w is None: w=j; 
        j+=1
        if j-i>400: return None
    if f is None or j>=len(ts): return None
    tr=ts[s:f]; neg=False
    if tr and tr[0]=='!': return None
    if tr and tr[0]=='?': return None
    st=ts[f+1:(w or j)]
    if w:
        for c in split(ts[w+1:j]):
            if ':' in c:
                q=c.index(':'); bounds[' '.join(c[:q])]+=c[q+1:]+['+']
    return params,consts,tr,st,bounds,j
def scan(crate,root):
    impls=[];traits=set();sealed={}
    for dp,dn,fs in os.walk(root):
        dn[:]=[d for d in dn if d not in('tests','benches','examples','test','fuzz','stdarch','portable-simd','backtrace','coretests','alloctests','target')]
        for fn in fs:
            if not fn.endswith('.rs') or fn in('tests.rs',): continue
            s=open(os.path.join(dp,fn),errors='replace').read()
            ts=toks(s)
            ftr={ts[i+1] for i in range(len(ts)-1) if ts[i]=='trait'}
            for x in ftr: sealed.setdefault(x,set()).add(fn+dp)
            for i,t in enumerate(ts):
                if t=='trait' and i+1<len(ts) and re.match(r'[A-Za-z_]\w*$',ts[i+1]): traits.add(ts[i+1])
                if t!='impl' or (i and ts[i-1] in(':','->','&','(','<',',','+','=','mut','|','dyn') or (i and ts[i-1].startswith("'"))): continue
                r=parse_impl(ts,i)
                if not r: continue
                params,consts,tr,st,bounds,j=r
                if any(t.startswith('$') and ts[i+1:j].count(t) for t in st) and st[0].startswith('$') : pass
                T=ty(tr,params); S=ty(st,params); isstd=bool(tr) and tr[0]!='<' and [x for x in tr if x!='::'][0] in('std','core','alloc','_core')
                if T[0]!='c': continue
                body=ts[j:match(ts,j)] if ts[j]=='{' else []
                spec=(i and ts[i-1]=='default') or any(body[k]=='default' and body[k+1] in('fn','unsafe','type','const') for k in range(len(body)-1))
                impls.append(dict(isstd=isstd,localtr=(T[1].split('::')[-1] in ftr),crate=crate,file=os.path.relpath(os.path.join(dp,fn),root),trait=T[1].split('::')[-1],targs=T[2],self=S,selftoks=' '.join(st),params=params,bounds={k:' '.join(v) for k,v in bounds.items()},head='impl '+' '.join(ts[i+1:j]),spec=bool(spec),macro=any('$' in x for x in tr+st)))
    
    for im in impls:
        if len(sealed.get(im['trait'],()))>1 and im['localtr']: im['perfile']=im['file']
    return impls,traits
std=[];stdtr=set()
for c in('core','alloc','std'):
    a,b=scan('std',os.path.join(LIB,c,'src')); std+=a; stdtr|=b
crates={}
for d in sorted(os.listdir(REG)):
    m=re.match(r'(.+?)-(\d.*)$',d); crates[m[1]]=d  # last version wins
allc={}
for n,d in crates.items(): allc[n]=scan(n,os.path.join(REG,d))
# keys
def key(im,tr): return (im['crate'],im['trait']) if im['trait'] in tr else None
byk=collections.defaultdict(list); owner=collections.defaultdict(set)
for im in std: byk[('std',im['trait'])].append(im)
for n,(ims,tr) in allc.items():
    for t in tr: owner[t].add(n)
for n,(ims,tr) in allc.items():
    for im in ims:
        t=im['trait']
        if im['isstd'] and t in stdtr: k=('std',t)
        elif t in tr: k=(n,t+(('@'+im['perfile']) if 'perfile' in im else ''))
        elif t in stdtr: k=('std',t)
        elif len(owner[t])==1: k=(next(iter(owner[t])),t)
        else: k=('?'+'|'.join(sorted(owner[t])),t)
        im['key']=k; byk[k].append(im)
for im in std: im['key']=('std',im['trait'])
def ren(t,p): return ('v',p+t[1]) if t[0]=='v' else ('c',t[1],[ren(a,p) for a in t[2]])
def walk(t,s):
    while t[0]=='v' and t[1] in s: t=s[t[1]]
    return t
def occ(v,t,s):
    t=walk(t,s)
    return t==('v',v) if t[0]=='v' else any(occ(v,a,s) for a in t[2])
def uni(a,b,s):
    a=walk(a,s);b=walk(b,s)
    if a[0]=='v':
        if a==b: return True
        if occ(a[1],b,s): return False
        s[a[1]]=b; return True
    if b[0]=='v': return uni(b,a,s)
    if a[1]!=b[1] or len(a[2])!=len(b[2]): return False
    return all(uni(x,y,s) for x,y in zip(a[2],b[2]))
def overlap(x,y):
    s={}
    if not uni(ren(x['self'],'a.'),ren(y['self'],'b.'),s): return False
    xa,ya=x['targs'],y['targs']
    if len(xa)!=len(ya): 
        n=max(len(xa),len(ya)); xa=xa+[x['self']]*(n-len(xa)); ya=ya+[y['self']]*(n-len(ya))
    return all(uni(ren(p,'a.'),ren(q,'b.'),s) for p,q in zip(xa,ya))
IGN={'Sized','Send','Sync','Unpin'}
def real(im):
    v=im['self'][1]; r=[]
    for k,b in im['bounds'].items():
        bs=[x for x in split(b.split(),'+') if x]
        bs=[x for x in bs if not x[0].startswith("'") and x[0]!='?' and x[-1]!='Sized']
        if bs: r.append(k+': '+' + '.join(' '.join(x) for x in bs))
    return r
rows=[];seen=set()
for k,ims in byk.items():
    for im in ims:
        if im['self'][0]!='v' or im['self'][1].startswith('?'): continue
        sig=(im['crate'],im['head'])
        if sig in seen: continue
        seen.add(sig)
        others=[];d=set()
        for o in ims:
            if o is im or (o['crate'],o['head'])==sig or o['head'] in d: continue
            d.add(o['head']); others.append(o)
        ov=[o for o in others if overlap(im,o)]
        uns=lambda o:o['self'][0]=='c' and (o['self'][1] in('str','slice','CStr','OsStr','Path','ByteStr') or o['self'][1].startswith('dyn')) and 'Sized' not in json.dumps(im['bounds'])
        if im['spec'] or any(o['spec'] for o in ov): c='spec'
        elif not ov: c='sole' if not others else 'header'
        elif all(uns(o) for o in ov): c='sized'
        else: c='neg'
        rows.append(dict(crate=im['crate'],trait='::'.join(k),head=im['head'],bounds=real(im),rawb=im['bounds'],me=im['self'][1],params=list(im['params']),targs=json.dumps(im['targs']),cls=c,n=len(others),ov=[(o['crate'],o['head'][:140]) for o in ov],nov=len(ov),file=im['file'],intrait=k[0]==im['crate'],selfpath=im['selftoks']))
json.dump(rows,open(sys.argv[2],'w'),indent=1)
for nm,f in(('std',lambda r:r['crate']=='std'),('crates',lambda r:r['crate']!='std')):
    R=[r for r in rows if f(r)]
    c=collections.Counter(r['cls']+('/bounded' if r['bounds'] else '/free') for r in R)
    print(nm,len(R),dict(c), 'crates with any',len({r['crate'] for r in R}))
print(len(crates),'crates', sum(len(a) for a,_ in allc.values()),'trait impls;',len(std),'std trait impls')

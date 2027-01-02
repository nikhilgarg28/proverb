"""Put the compiler's own corrections (scratch-sw/fixes.tsv) into the programs
written inside Rust files. Positions are found in the text before any of them."""
import ast,collections,subprocess,sys
files=[f for f in subprocess.check_output(['git','ls-files','compiler','examples','std','litmus-packages'],text=True).split() if f.endswith('.rs') and ('/tests' in f or '/src/' in f) or f.endswith(('.prvb','.json','.md')) and not f.startswith('compiler/crates/types/tests/typed/')]
files=[f for f in files if '/src/' not in f or not f.endswith('.rs') or f.endswith(('from_source.rs','foreign_tests.rs')) or '/tests/' in f]
src={f:open(f).read() for f in files}
def unrust(s):
    # Rust's {:?}
    out=[];i=0
    while i<len(s):
        c=s[i]
        if c!='\\': out.append(c);i+=1;continue
        n=s[i+1]
        if n=='u':
            j=s.index('}',i);out.append(chr(int(s[i+3:j],16)));i=j+1;continue
        out.append({'n':'\n','t':'\t','r':'\r','0':'\0'}.get(n,n));i+=2
    return ''.join(out)
fix=[]
for l in open('scratch-sw/fixes.tsv'):
    p=l.rstrip('\n').split('\t')
    if len(p)==4: fix.append(tuple(unrust(x[1:-1]) for x in p))

def canon(t,rs):
    """The text without spaces, with runs of one brace as one, and the place of each character."""
    out=[];at=[];i=0;n=len(t)
    while i<n:
        c=t[i]
        if rs and c=='\\' and i+1<n:
            d=t[i+1]
            if d in 'nt\n' : i+=2;continue
            if d in '"\\': out.append(d);at.append(i);i+=2;continue
        if c.isspace(): i+=1;continue
        if c in '{}' and out and out[-1]==c: i+=1;continue
        out.append(c);at.append(i);i+=1
    return ''.join(out),at
cs={f:canon(t,not f.endswith('.prvb')) for f,t in src.items()}
edits=collections.defaultdict(set); lost=[]; weak=[]
for b,o,a,n in fix:
    cb,_=canon(b,False);co,_=canon(o,False);ca,_=canon(a,False)
    found=[]
    for k in ((8,8),(20,3),(4,20)):
        seed=cb[-k[0]:]+co+ca[:k[1]]
        for f,(t,at) in cs.items():
            i=t.find(seed)
            while i>=0:
                p=i+len(cb[-k[0]:]); q=p+len(co); x=y=0
                while x<len(cb) and p-x-1>=0 and t[p-x-1]==cb[-x-1]: x+=1
                while y<len(ca) and q+y<len(t) and t[q+y]==ca[y]: y+=1
                found.append((x+y,x,y,f,p,q)); i=t.find(seed,i+1)
    best=max(found,default=(0,))[0]
    if best<28: lost.append((b[-50:],o,a[:50],n,best)); continue
    for z,x,y,f,p,q in set(found):
        if z<best: continue
        at=cs[f][1]; edits[f].add((at[p],at[q],n))
total=0
for f,es in edits.items():
    t=src[f]; last=len(t)+1; done=[]
    for s,e,n in sorted(es,reverse=True):
        if e>last: print('overlap',f,s,t[s:e]); continue
        t=t[:s]+n+t[e:]; last=s; total+=1
    if '--write' in sys.argv: open(f,'w').write(t)
print(len(fix),'corrections;',total,'places in',len(edits),'files;',len(lost),'not found')
for l in lost[:int(sys.argv[-1]) if sys.argv[-1].isdigit() else 15]: print(l)

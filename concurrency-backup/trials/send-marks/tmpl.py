import re,glob
def params(m):
    s=m[2]; parts=[]; d=0; cur=''
    for ch in s:
        if ch in '<(': d+=1
        if ch in '>)': d-=1
        if ch==',' and d==0: parts.append(cur); cur=''
        else: cur+=ch
    parts.append(cur); out=[]
    for p in parts:
        q=p.strip(); lead=p[:len(p)-len(p.lstrip())]
        n=re.match(r'([A-Z]\w*)(?:: (.*))?$',q,re.S)
        if not n: out.append(p); continue
        b=n[2]
        if b is None: q+=': ?Send'
        elif '?Discard' in b: q=q.replace('?Discard','?Discard + ?Send',1)
        else: q=n[1]+': ?Send + '+b
        out.append(lead+q)
    return m[1]+'<'+','.join(out)+'>'
for f in glob.glob('std/*.template')+glob.glob('std/tuple/*.template'):
    s=open(f).read()
    s=re.sub(r'((?:^|\n)\s*(?:unsafe |trusted )?impl|(?:fn|struct|trait) \w+)<((?:[^<>]|<[^<>]*>)*)>',params,s)
    open(f,'w').write(s)
p='compiler/xtask/src/stdgen.rs'; s=open(p).read()
s=s.replace(': ?Discard + ',': ?Discard + ?Send + '); open(p,'w').write(s)

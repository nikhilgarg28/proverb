import json,re,subprocess
fs=subprocess.run("git ls-files 'litmus*' | grep json$",shell=True,capture_output=True,text=True).stdout.split()
pat=re.compile(r'(?<=[\])A-Za-z0-9_?])((?:\.\*)+)')
OPEN={')':'(',']':'['}
def start(s,e):
    """where the value that ends at e begins"""
    i=e
    while True:
        if s[i-1] in OPEN:
            d=0
            while True:
                i-=1
                if s[i] in ')]': d+=1
                if s[i] in '([': d-=1
                if d==0: break
            if re.match(r'[A-Za-z0-9_]',s[i-1]): continue
        else:
            while re.match(r'[A-Za-z0-9_]',s[i-1]): i-=1
        if s[i-1]=='.' and s[i-2] not in '.* ': i-=1; continue
        return i
TWO={'constants/cycle-through-member-tables':'f','constants/hidden-type-argument':'c','constants/hidden-type-borrow':'c','constants/hidden-type-in-contract':'c','constants/hidden-type-length':'c','constants/hidden-type-table':'c','constants/hidden-type-value':'c','constants/hidden-type-label':'s','deref/generic':'d','deref/step-builtin':'n'}
out=[]
for f in fs:
    if 'written-star' in f or 'as-in-rust/postfix' in f: continue
    raw=open(f).read(); d=json.loads(raw); new=raw
    key=next((k for k in TWO if k in f),None)
    def conv(v,code):
        while True:
            m=pat.search(v)
            if not m: return v
            if v[:m.start()].split('\n')[-1].lstrip().startswith('//'): raise Exception(f)
            a=start(v,m.start()); base=v[a:m.start()]
            stars='*'*(len(m.group(1))//2+(1 if key and base==TWO[key] and code else 0))
            after=v[m.end():m.end()+1]
            text=stars+base
            if after in '.[?' and after and re.match(r'\.[a-z0-9]|\[|\?',v[m.end():]) : text='('+text+')'
            v=v[:a]+text+v[m.end():]
    for k in ['question']:
        if k in d and pat.search(d[k]): new=new.replace(json.dumps(d[k],ensure_ascii=False),json.dumps(conv(d[k],False),ensure_ascii=False))
    for k,v in d.get('files',{}).items():
        if isinstance(v,str) and k.endswith('.prvb') and pat.search(v):
            old=json.dumps(v,ensure_ascii=False); assert old in new,f
            new=new.replace(old,json.dumps(conv(v,True),ensure_ascii=False))
    e=d.get('error')
    if isinstance(e,dict) and pat.search(e.get('contains','')):
        new=new.replace(json.dumps(e['contains'],ensure_ascii=False),json.dumps(conv(e['contains'],False),ensure_ascii=False))
    if new!=raw: open(f,'w').write(new); out.append(f)
print(len(out))

import re,sys,os,collections
root=sys.argv[1]; out=[]
for d,_,fs in os.walk(root):
    low=d.lower()
    if any(('/'+x) in low for x in ('tests','benches','examples')): continue
    for f in fs:
        if not f.endswith('.rs'): continue
        p=os.path.join(d,f)
        try: s=open(p,encoding='utf8').read()
        except Exception: continue
        for m in re.finditer(r'thread_local!\s*[\{\(]',s):
            i=m.end(); depth=1; j=i
            while j<len(s) and depth:
                if s[j] in '{(': depth+=1
                elif s[j] in '})': depth-=1
                j+=1
            body=s[i:j-1]
            for n in re.finditer(r'static\s+(\w+)\s*:\s*(.+?)\s*=\s*',body,re.S):
                out.append((os.path.relpath(p,root).split('/')[0],n.group(1),re.sub(r'\s+',' ',n.group(2))[:110]))
for o in out: print('\t'.join(o))

import re,sys
R=re.compile(r'<<<<<<< origin/codex/typed-macros-build\n(.*?)=======\n(.*?)>>>>>>> 832293dc6e\n',re.S)
def go(path,plan):
    s=open(path).read(); i=-1
    def f(m):
        nonlocal i; i+=1
        p=plan[i] if i<len(plan) else None
        a,b=m[1],m[2]
        if p is None: return m[0]
        if p=='a': return a
        if p=='b': return b
        if p=='ab': return a+b
        if p=='ba': return b+a
        if p=='a b': return a+'\n'+b
        if callable(p): return p(a,b)
        return p
    s=R.sub(f,s); open(path,'w').write(s); print(path,i+1,'left',len(R.findall(s)))

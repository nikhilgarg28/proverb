import re,sys
def close(s,i):
    d=0
    while True:
        if s[i]=='{': d+=1
        if s[i]=='}':
            d-=1
            if d==0: return i
        i+=1
for f in sys.argv[1:]:
    s=open(f).read()
    while True:
        m=re.search(r"match (Atomic::new\([^\n]*?\)) \{\s*Err\(_\w*\) => \d+,\s*Ok\((\w+)\) => ",s)
        if not m: break
        end=close(s,s.index('{',m.start()))
        body=s[m.end():end].strip().rstrip(',').strip()
        if body.startswith('{'): body=body[1:-1].strip()
        s=s[:m.start()]+f"let {m[2]} = {m[1]};\n    {body}"+s[end+1:]
    open(f,'w').write(s)

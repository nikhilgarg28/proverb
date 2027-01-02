import re,subprocess,sys
fs=subprocess.check_output("git diff --name-only origin/main -- compiler examples std litmus-packages",shell=True,text=True).split()
new=subprocess.check_output("git diff origin/main -U0 -- compiler examples std litmus-packages",shell=True,text=True)
for f in fs:
    if not f.endswith(('.prvb','.rs')) or ('/tests' not in f and 'from_source' not in f and not f.startswith('examples')): continue
    s=open(f).read(); out=s; 
    for m in reversed(list(re.finditer(r'\blet (\w+) = (\w+);',s))):
        n,src=m.groups()
        if src in('true','false') or src[0].isdigit(): continue
        e=re.search(r'\bfn \w+',s[m.end():]); end=m.end()+(e.start() if e else len(s)-m.end()); end=min(end,m.end()+1500)
        body=s[m.end():end]
        star=r'(?<![&\w)\]])\*'+n+r'\b'
        hits=[h for h in re.finditer(star,body) if not re.search(r'[\w)\]] $',body[:h.start()]) or re.search(r'(return|in|if|while|match) $',body[:h.start()])]
        if not hits: continue
        nb=body
        for h in reversed(hits): nb=nb[:h.start()]+nb[h.start()+1:]
        print(f.split('/',2)[-1],s.count('\n',0,m.start())+1,'|',m.group(0),'|',[body[max(0,h.start()-15):h.end()+8].replace('\n',' ') for h in hits])
        out=out[:m.start()]+f'let {n} = *{src};'+nb+out[end:]
        s2=out
    if '--write' in sys.argv and out!=s: open(f,'w').write(out)

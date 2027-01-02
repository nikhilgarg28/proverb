import re,sys
sys.path.insert(0,'/tmp/gen')
from reflow import reflow
ROOT='/home/user/proverb/'
class Ch:
    def __init__(s,p): s.p=ROOT+p; s.t=open(s.p).read()
    def rule(s,id):
        m=re.search(r'^r\['+re.escape(id)+r'\]\n(.*?)(?=^r\[|^## |\Z)',s.t,re.S|re.M)
        assert m,id
        return m
    def set(s,id,body):
        m=s.rule(id); s.t=s.t[:m.start()]+'r['+id+']\n'+body.strip('\n')+'\n\n'+s.t[m.end():]
    def add_after(s,id,new,body):
        m=s.rule(id); s.t=s.t[:m.end()]+'r['+new+']\n'+body.strip('\n')+'\n\n'+s.t[m.end():]
    def sub(s,a,b,n=1):
        # match regardless of line breaks
        pat=r'\s+'.join(re.escape(w) for w in a.split())
        k=len(re.findall(pat,s.t)); assert k==n,(k,a)
        s.t=re.sub(pat,lambda _:b,s.t)
    def save(s):
        s.t=reflow(s.t); s.t=re.sub(r'\n{3,}','\n\n',s.t).rstrip('\n')+'\n'
        open(s.p,'w').write(s.t)

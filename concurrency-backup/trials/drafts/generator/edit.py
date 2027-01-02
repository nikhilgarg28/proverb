import textwrap,re
def wrap(s,width=98):
    out=[]
    for block in s.strip('\n').split('\n\n'):
        if block.startswith('```') or block.startswith('|') or block.startswith('r['):
            if block.startswith('r['):
                head,_,rest=block.partition('\n'); out.append(head+('\n'+wrap(rest,width).rstrip('\n') if rest else '')); continue
            out.append(block); continue
        items=re.split(r'(?m)^(?=- )',block)
        r=[]
        for it in items:
            if not it.strip(): continue
            t=' '.join(it.split())
            if it.startswith('- '): r.append(textwrap.fill(t,width,subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
            else: r.append(textwrap.fill(t,width,break_long_words=False,break_on_hyphens=False))
        out.append('\n'.join(r))
    return '\n\n'.join(out)+'\n'
class Doc:
    def __init__(s,p): s.p=p; s.t=open(p).read()
    def sub(s,old,new,raw=False):
        """`old` is matched with any white space between its words; the paragraphs it touches are wrapped again"""
        pat=r'\s+'.join(re.escape(w) for w in old.split())
        m=list(re.finditer(pat,s.t)); assert len(m)==1,(len(m),old[:80])
        a,b=m[0].span()
        s.t=s.t[:a]+new+s.t[b:]
        if raw: return
        # rewrap the touched paragraph(s)
        pa=s.t.rfind('\n\n',0,a)+2; e=a+len(new); pb=s.t.find('\n\n',e); pb=len(s.t) if pb<0 else pb
        if s.t[:pa].count('```')%2: raise SystemExit('in code: '+old[:60])
        s.t=s.t[:pa]+wrap(s.t[pa:pb]).rstrip('\n')+s.t[pb:]
    def save(s): open(s.p,'w').write(s.t)

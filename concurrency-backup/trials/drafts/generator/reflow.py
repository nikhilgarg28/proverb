import re,textwrap
def reflow(s,w=98):
    out=[];buf=[];code=False
    def flush():
        nonlocal buf
        if not buf: return
        m=re.match(r'^(\s*)([-*]|\d+\.) ',buf[0]); text=' '.join(x.strip() for x in buf)
        k=dict(break_long_words=False,break_on_hyphens=False)
        out.extend(textwrap.wrap(text,w,initial_indent=m.group(1),subsequent_indent=m.group(1)+'  ',**k) if m else textwrap.wrap(text,w,**k)); buf=[]
    for l in s.split('\n'):
        if l.startswith('```'): flush(); code=not code; out.append(l); continue
        if code or l.startswith(('|','#','r[')) or not l.strip(): flush(); out.append(l); continue
        if re.match(r'^\s*([-*]|\d+\.) ',l): flush()
        buf.append(l)
    flush(); return '\n'.join(out)

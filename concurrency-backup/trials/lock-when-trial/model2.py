# lock_when with two different conditions: A waits for x > 0, B for y > 0. A sleeper that
# was woken and finds its condition false keeps its place in the order. T is a holder that
# takes one x without waiting (try or plain lock), X/Y are waiters that may be cancelled.
def explore(kinds, walk=True, place=True):
    n=len(kinds); want={'A':0,'X':0,'B':1,'Y':1}
    start=(0,(),(0,0),tuple(('take','cs',None,0,0) for _ in kinds)); seen={start}; todo=[start]; bad={}
    def ok(j,v): return v[want[kinds[j]]]>0
    while todo:
        s=todo.pop(); word,lst,val,ts=s; out=[]
        for i,(pc,cont,pend,flag,alive) in enumerate(ts):
            k=kinds[i]
            def go(t,word=word,lst=lst,val=val,others=None):
                l=list(others or ts); l[i]=t; out.append((word,lst,val,tuple(l)))
            def upd(j,f): l=list(ts); l[j]=f(l[j]); return l
            if pc=='take': go((cont if word==0 else 'slow',cont,pend,flag,alive),word=1 if word==0 else word)
            elif pc=='slow': go((cont if word==0 else 'wsleep',cont,pend,flag,alive),word=2)
            elif pc=='wsleep': go(('wasleep' if word==2 else 'slow',cont,pend,flag,alive))
            elif pc=='cs':
                v=list(val)
                if k=='P': v[0]+=1; v[1]+=1
                elif k=='Q': v[1]+=1
                elif k=='T': v[0]=max(0,v[0]-1)
                elif ok(i,val): v[want[k]]-=1
                else:
                    l=tuple(sorted(lst+(i,))) if place else lst+(i,)
                    go(('free','nwait',None,0,1),lst=l); continue
                v=tuple(v); hit=next((j for j in lst if ok(j,v)),None) if walk or k!='T' else None
                go(('free','end',hit,flag,alive),val=v,lst=tuple(j for j in lst if j!=hit))
            elif pc=='free':
                sl=[j for j in range(n) if ts[j][0]=='wasleep']; nxt='flag' if pend is not None else cont
                if word==2 and sl:
                    for j in sl: go((nxt,cont,pend,flag,alive),word=0,others=upd(j,lambda t:('slow',)+t[1:]))
                else: go((nxt,cont,pend,flag,alive),word=0)
            elif pc=='flag':
                if not ts[pend][4]: bad.setdefault('writes to a node that is gone',s)
                go(('nwake',cont,pend,flag,alive),others=upd(pend,lambda t:t[:3]+(1,t[4])))
            elif pc=='nwake':
                go((cont,cont,None,flag,alive),others=upd(pend,(lambda t:('nwait',)+t[1:]) if ts[pend][0]=='nasleep' else (lambda t:t)))
            elif pc in('nwait','nasleep'):
                if pc=='nwait': go(('take','cs',None,0,0) if flag else ('nasleep',cont,pend,flag,alive))
                if k in 'XY' and not flag: go(('take','cancel',None,flag,alive))
            elif pc=='cancel':
                if i in lst: go(('free','end',None,flag,0),lst=tuple(j for j in lst if j!=i))
                else:
                    hit=next((j for j in lst if ok(j,val)),None)
                    go(('free','gone',hit,flag,alive),lst=tuple(j for j in lst if j!=hit))
            elif pc=='gone' and flag: go(('end','end',None,0,0))
        out=[x for x in out if x!=s]
        if not out:
            for i,t in enumerate(ts):
                if t[0] in('wasleep','gone'): bad.setdefault('stuck',s)
                if t[0]=='nasleep' and ok(i,val): bad.setdefault('asleep although its condition holds',s)
        for x in out:
            if x not in seen: seen.add(x); todo.append(x)
    return len(seen),bad
for kinds in ('ABP','ABPT','ABQT','AABP','XBPT','XYP','AYPT','ABPQT','XBPQT'):
    c,b=explore(kinds); print(kinds,c,'states',b or 'fine')
print('back to the end instead:',explore('ABPT',place=False)[1] or 'fine')

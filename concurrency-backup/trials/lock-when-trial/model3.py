# lock_when as RFC 0231 has it: a chosen entry stays in the list with a mark, set under the lock;
# its own thread takes it out. A, B wait for x>0 / y>0, X, Y the same and may be cancelled,
# P makes both true, Q only y, T takes one x and never waits for a condition.
def explore(kinds, cancel_asks=True, skip=True):
    n=len(kinds); want={'A':0,'X':0,'B':1,'Y':1}
    # state: word, list in order of arrival, value, threads (pc, continuation, whom to wake, mark, entered once)
    start=(0,(),(0,0),tuple(('take','cs',None,0) for _ in kinds)); seen={start}; todo=[start]; bad={}
    ok=lambda j,v: v[want[kinds[j]]]>0
    while todo:
        s=todo.pop(); word,lst,val,ts=s; out=[]
        def choose(l,v,me=None):
            return next((j for j in l if j!=me and not (skip and ts[j][3]) and ok(j,v)),None)
        for i,(pc,cont,wake,mark) in enumerate(ts):
            k=kinds[i]
            def go(t,word=word,lst=lst,val=val,mk=None,others=None):
                l=list(others or ts); l[i]=t
                if mk is not None: l[mk]=l[mk][:3]+(1,)
                out.append((word,lst,val,tuple(l)))
            if pc=='take': go((cont if word==0 else 'slow',cont,wake,mark),word=word or 1)
            elif pc=='slow': go((cont if word==0 else 'wsleep',cont,wake,mark),word=2)
            elif pc=='wsleep': go(('wasleep' if word==2 else 'slow',cont,wake,mark))
            elif pc=='cs':
                v=list(val)
                if k=='P': v=[v[0]+1,v[1]+1]
                elif k=='Q': v[1]+=1
                elif k=='T': v[0]=max(0,v[0]-1)
                elif ok(i,val): v[want[k]]-=1
                else: go(('free','nwait',None,0),lst=lst if i in lst else lst+(i,)); continue
                l=tuple(j for j in lst if j!=i); v=tuple(v); h=choose(l,v)
                go(('free','end',h,0),val=v,lst=l,mk=h)
            elif pc=='cancel':
                l=tuple(j for j in lst if j!=i); h=choose(l,val) if mark and cancel_asks else None
                go(('free','end',h,0),lst=l,mk=h)
            elif pc=='free':
                sl=[j for j in range(n) if ts[j][0]=='wasleep']; nxt='nwake' if wake is not None else cont
                if word==2 and sl:
                    for j in sl:
                        l=list(ts); l[j]=('slow',)+l[j][1:]; go((nxt,cont,wake,mark),word=0,others=l)
                else: go((nxt,cont,wake,mark),word=0)
            elif pc=='nwake':
                l=list(ts)
                if l[wake][0]=='nasleep': l[wake]=('nwait',)+l[wake][1:]
                go((cont,cont,None,mark),others=l)
            elif pc=='nwait': go(('take','cs',None,mark) if mark else ('nasleep',cont,None,mark))
            if pc in('nwait','nasleep') and k in 'XY': go(('take','cancel',None,mark))
        # the claim, in every state in which the lock is free
        if word==0 and not any(t[3] for t in ts) and any(ok(j,val) for j in lst if ts[j][0] in('nwait','nasleep')):
            bad.setdefault('asleep although its condition holds',s)
        if not out and any(t[0] not in('end','nasleep') for t in ts): bad.setdefault('stuck',s)
        if any((t[2] is not None and False) for t in ts): pass
        for x in out:
            if x not in seen: seen.add(x); todo.append(x)
    return len(seen),bad
for kinds in ('ABP','ABPT','ABQT','AABP','XBPT','XYP','AYPT','XXAP','ABPQT','XBPQT','AXTPP'):
    c,b=explore(kinds); print(kinds,c,'states',b or 'fine')
print('cancelled one asks nobody:',list(explore('XAP',cancel_asks=False)[1]) or 'fine')

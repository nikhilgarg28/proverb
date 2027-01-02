# Every interleaving of lock_when where the one who unlocks looks for a sleeper
# whose condition holds and wakes it. word: 0 free, 1 taken, 2 taken, others may sleep.
import sys
def explore(kinds, wait_for_flag=True, repass=True):
    # thread: (pc, next pc after taking, pending node to wake, node flag, node alive)
    n=len(kinds); start=(0,(),0,tuple(('take','cs',None,0,0) for _ in kinds))
    seen={start}; todo=[start]; bad={}
    def note(k,s): bad.setdefault(k,s)
    while todo:
        s=todo.pop(); word,lst,val,ts=s; out=[]
        for i,(pc,cont,pend,flag,alive) in enumerate(ts):
            k=kinds[i]
            def go(t,word=word,lst=lst,val=val,others=None):
                l=list(others or ts); l[i]=t; out.append((word,lst,val,tuple(l)))
            def upd(j,f):
                l=list(ts); l[j]=f(l[j]); return l
            if pc=='take':
                go((cont if word==0 else 'slow',cont,pend,flag,alive),word=1 if word==0 else word)
            elif pc=='slow':
                go((cont if word==0 else 'wsleep',cont,pend,flag,alive),word=2)
            elif pc=='wsleep':
                # goes to sleep only if the word is still 2; may also return without cause
                go(('wasleep' if word==2 else 'slow',cont,pend,flag,alive))
            elif pc=='cs':
                if k=='P': v=val+1
                elif val>0: v=val-1
                else:
                    go(('free','nwait',None,0,1),lst=lst+(i,)); continue
                hit=next((j for j in lst if v>0),None)   # all sleepers want val > 0
                go(('free','end',hit,flag,alive),val=v,lst=tuple(j for j in lst if j!=hit))
            elif pc=='free':
                sl=[j for j in range(n) if ts[j][0]=='wasleep']
                nxt='flag' if pend is not None else cont
                if word==2 and sl:
                    for j in sl: go((nxt,cont,pend,flag,alive),word=0,others=upd(j,lambda t:('slow',)+t[1:]))
                else: go((nxt,cont,pend,flag,alive),word=0)
            elif pc=='flag':
                if not ts[pend][4]: note('writes to a node that is gone',s)
                go(('nwake',cont,pend,flag,alive),others=upd(pend,lambda t:t[:3]+(1,t[4])))
            elif pc=='nwake':
                f=(lambda t:('nwait',)+t[1:]) if ts[pend][0]=='nasleep' else (lambda t:t)
                go((cont,cont,None,flag,alive),others=upd(pend,f))
            elif pc=='nwait':
                if flag: go(('take','cs',None,0,0))
                else: go(('nasleep',cont,pend,flag,alive))
                if k=='X' and not flag: go(('take','cancel',None,flag,alive))
            elif pc=='nasleep' and k=='X': go(('take','cancel',None,flag,alive))
            elif pc=='cancel':
                if i in lst: go(('free','end',None,flag,0),lst=tuple(j for j in lst if j!=i))
                else:
                    # woken as it was cancelled: pass the wake on
                    hit=next((j for j in lst if val>0),None) if repass else None
                    c='gone' if wait_for_flag else 'end'
                    go(('free',c,hit,flag,alive if wait_for_flag else 0),lst=tuple(j for j in lst if j!=hit))
            elif pc=='gone':
                if flag: go(('end','end',None,0,0))
        out=[x for x in out if x!=s]
        if not out:
            for i,t in enumerate(ts):
                if t[0]=='wasleep': note('asleep at the lock for good',s)
                if t[0]=='nasleep' and val>0: note('asleep although its condition holds',s)
                if t[0]=='gone': note('stuck in cancel',s)
        if sum(t[0] in('cs','free','cancel') for t in ts)>1: note('two holders',s)
        for x in out:
            if x not in seen: seen.add(x); todo.append(x)
    return len(seen),bad
for kinds in ('CP','CCP','CCPP','XCP','XCPP','XXCP','CCCPP'):
    c,b=explore(kinds); print(kinds,c,'states',b or 'fine')
print('cancel returns at once:',*list(explore('XCP',wait_for_flag=False)[1]))
print("cancel doesn't pass the wake on:",*list(explore('XCP',repass=False)[1]))

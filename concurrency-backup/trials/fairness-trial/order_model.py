# Every pattern of ready sources: how many others can go before a ready one, by three rules.
import itertools
def worst(n,rule):
    start=(tuple(range(n)),(0,)*n); seen={start}; todo=[start]; w=0
    while todo:
        o,c=todo.pop()
        for r in range(1,1<<n):
            ready=[i for i in range(n) if r>>i&1]
            if rule=='listed': p=min(ready); o2=o
            elif rule=='after the last': p=next(i for i in o if i in ready); k=o.index(p); o2=o[k+1:]+o[:k+1]
            else: p=next(i for i in o if i in ready); o2=tuple(i for i in o if i!=p)+(p,)
            c2=tuple(0 if i==p or i not in ready else c[i]+1 for i in range(n))
            w=max(w,*c2)
            if w>20: return 'no limit'
            if (o2,c2) not in seen: seen.add((o2,c2)); todo.append((o2,c2))
    return w
for n in (2,3,4,5): print(n,{r:worst(n,r) for r in('listed','after the last','longest ago')})
# two sources always ready, a third every other call: who gets the calls?
for rule in('after the last','longest ago'):
    o=[0,1,2]; got=[0]*3
    for t in range(6000):
        ready=[0,1]+([2] if t%2 else [])
        p=next(i for i in o if i in ready); got[p]+=1
        if rule=='longest ago': o=[i for i in o if i!=p]+[p]
        else: k=o.index(p); o=o[k+1:]+o[:k+1]
    print(rule,got)

import re
t=open('scratch-sw/cd.out',errors='replace').read()
pat=re.compile(r'--> /\S*?/((?:tests|src)/\S+?\.prvb):(\d+):\d+\n(?:.*\n){1,12}?help: [^\n]*\n *\|\n(\d+) \| ?(.*)\n')
import glob
done=set()
for f,l,l2,new in pat.findall(t):
    print(f,l2,new)
    c=[g for g in glob.glob('examples/*/'+f)]
    c=[g for g in c if len(open(g).read().split('\n'))>=int(l2)]
    ok=0
    for g in c:
        L=open(g).read().split('\n'); old=L[int(l2)-1]
        # insert the stars that new has over old
        if (g,l2) in done: continue
        if old.replace('*','').replace(' ','').replace('&','')==new.replace('*','').replace(' ','').replace('&',''):
            L[int(l2)-1]=new; open(g,'w').write('\n'.join(L)); ok=1; done.add((g,l2))
    if not ok: print('   NOT APPLIED',c)

import sys,re,subprocess; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
C='compiler/crates/'
go(C+'eval/src/lib.rs',['b','b'])
go('foundation/mem/mod.prvb',['ab','b'])
p='std/mem.prvb'; s=open(p).read()
i=s.index('// A `Static<T>` leads to'); j=s.index('impl<T: Literal> Deref for Static<T>')
s=s[:i]+s[j:]; open(p,'w').write(s)

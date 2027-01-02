import sys; sys.path.insert(0,'/private/tmp/claude-502/s/801050183168/scratchpad')
from res import go
C='compiler/crates/'
p=C+'syntax/src/items.rs'; s=open(p).read()
o='''            self.close(m, Attr);
            return;
        // Field metadata'''
assert s.count(o)==1
s=s.replace(o,o.replace('return;\n','return;\n        }\n')); open(p,'w').write(s)
go('design/decisions/README.md',['ba'])
T=lambda a,b:a.rstrip('\n')+'\n}\n\n#[test]\n'+b
go(C+'syntax/tests/configuration.rs',[None])
go(C+'types/tests/types.rs',[None])
go(C+'fmt/tests/style.rs',[None,None,None])
go(C+'eval/README.md',[
 lambda a,b:b.replace(' No compiler\nstage uses the evaluator yet.\n',' Macros use it to\nrun their checked code.\n'),
 'b',
 lambda a,b:b+a[a.index('\n## Expression-only helpers'):]])

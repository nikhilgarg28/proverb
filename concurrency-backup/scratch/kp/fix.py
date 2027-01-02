import sys
p=sys.argv[1]; s=open(p).read()
a='''        let own (i : TraitInstance) : Bool := i.file == s.file && i.node < s.node &&
          s.node < w.files[i.file]!.src.elems[i.node]!.next
'''
b='''        -- the implementation that the function is part of, whose body may
        -- lie in the other half of its module (`mod.spec.complete`)
        let own (i : TraitInstance) : Bool :=
          s.implementedTrait.isSome && s.traitContext == some i.application
'''
assert s.count(a)==1
open(p,'w').write(s.replace(a,b))

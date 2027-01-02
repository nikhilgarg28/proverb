import re,sys,subprocess
def blocks(p,f):
    s=open(p).read(); i=[0]
    def r(m):
        i[0]+=1; return f(i[0],m[1],m[2])
    s=re.sub(r"<<<<<<< HEAD\n(.*?)=======\n(.*?)>>>>>>> [^\n]*\n",r,s,flags=re.S); open(p,'w').write(s); print(p,i[0])
C='compiler/crates/'
blocks(C+'core/src/chapter13/layout.rs',lambda n,a,b:b.replace("s.fields.iter().map(|f| &f.1)","s.parts()"))
blocks(C+'core/src/chapter13/tests.rs',lambda n,a,b:b)
# both arms, the shared closing lines after the conflict close the second
blocks(C+'erase/src/chapter13/body.rs',lambda n,a,b:a+"        }\n"+b)
blocks(C+'erase/src/chapter13/body/shared.rs',lambda n,a,b:a+b)
L='lean/Proverb/CoreSpec/'
blocks(L+'Erase.lean',lambda n,a,b:a+b)
blocks(L+'Kernel.lean',lambda n,a,b:b.replace("d.fields.map (·.2)","d.parts"))
def mr(n,a,b):
    return a.split("  | .sizeOf")[0]+b
blocks(L+'MemRunLitmus.lean',mr)
blocks(L+'Print.lean',lambda n,a,b:"".join(l+"\n" for l in a.splitlines() if "cell" in l)+b)
blocks(L+'Run.lean',lambda n,a,b:b)
def k(n,a,b):
    xs=set(re.findall(r"CellLitmus\.\w+\.length",a)); return b.rstrip("\n")+"".join(" + "+x for x in sorted(xs))+"\n"
blocks('lean/CoreSpecKernelTests.lean',k)

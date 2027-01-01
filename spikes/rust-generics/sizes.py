# Two compilers that know only their own layouts. Proverb's side is this script, Rust's is rustc.
import subprocess,time,sys
def al(n,a): return (n+a-1)//a*a
# program types: fields are numbers (size), program types or Rust types
prog={'Node':['u32','Vec<Node>','HashMap<Node,Leaf>'],            # mentions itself behind pointers
      'Leaf':['u64','Pair<Small,Node>','Option<Vec<Node>>'],        # a Rust type that holds program types inline
      'Small':['u8','u8','u8'],
      'Top':['Pair<Leaf,Small>','Cell<Leaf>','[Small;5]']}
if len(sys.argv)>1: prog['Small']=['u8','Pair<Small,u32>']          # a type that holds itself
num={'u8':1,'u32':4,'u64':8}
rust=sorted({f for fs in prog.values() for f in fs if f not in num and f not in prog})
def ask(sizes):
    s='use std::{collections::HashMap,cell::{Cell,UnsafeCell},mem::MaybeUninit};\nstruct Pair<A,B>{a:A,b:B,c:u16}\n'
    for n,(z,a) in sizes.items(): s+=f'#[repr(C,align({a}))] struct {n}(UnsafeCell<MaybeUninit<[u8;{z}]>>);\n'
    s+='fn main(){'+''.join(f'println!("{{}} {{}}",size_of::<{r}>(),align_of::<{r}>());' for r in rust)+'}'
    open('a.rs','w').write(s); r=subprocess.run(['rustc','--edition','2024','-Awarnings','-Cpanic=abort','a.rs','-o','a'],capture_output=True,text=True)
    if r.returncode: print(r.stderr[:800]); sys.exit(1)
    return dict(zip(rust,[tuple(map(int,l.split())) for l in subprocess.run(['./a'],capture_output=True,text=True).stdout.split('\n') if l]))
sizes={n:(0,1) for n in prog}; t=time.time()
for k in range(1,20):
    theirs=ask(sizes); new={}
    for n,fs in prog.items():
        o,m=0,1
        for f in fs:
            z,a=(num[f],)*2 if f in num else theirs.get(f) or sizes[f]
            o=al(o,a)+z; m=max(m,a)
        new[n]=(al(o,m),m)
    print('round',k,new)
    if new==sizes: print('stable'); break
    sizes=new
else: print('never stable: a type holds itself')
print('%.2f s'%(time.time()-t))

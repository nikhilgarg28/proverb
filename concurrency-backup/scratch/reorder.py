import re,sys
root=sys.argv[1]
R='r: &AtomicRight<i, Free>'
for f in ('std/cell.prvb','std/cell_impl.prvb'):
    p=f'{root}/{f}'; s=open(p).read()
    # one-line methods
    s=re.sub(r'\(&self, ([^()\n]*), r: &AtomicRight<i, Free>\)',lambda m:f'(&self, {R}, {m[1]})',s)
    s=re.sub(r'\(&self, v: T, r: &LocalRight<i, Free>\)','(&self, r: &LocalRight<i, Free>, v: T)',s)
    # compare_exchange
    s=re.sub(r'(        &self,\n)(        expected: T,\n        v: T,\n        order: O,\n        failed: F,\n)(        r: &AtomicRight<i, Free>,\n)',r'\1\3\2',s)
    # swap_local
    for a,b in (('_r','_s'),('r','s')):
        s=s.replace(f'        other: &Self,\n        {a}: &LocalRight<i, Free>,\n',f'        {a}: &LocalRight<i, Free>,\n        other: &Self,\n')
    s=s.replace('self.cell.replace_local(v, &self.right)','self.cell.replace_local(&self.right, v)')
    s=s.replace('self.cell.swap_local(&other.cell, &self.right, &other.right)','self.cell.swap_local(&self.right, &other.cell, &other.right)')
    open(p,'w').write(s)
p=f'{root}/std/sync/atomic_impl.prvb'; s=open(p).read()
s=re.sub(r'self\.cell\.(load|store|swap|compare_exchange|fetch_\w+)\(([^()]*), &self\.right\)',r'self.cell.\1(&self.right, \2)',s)
open(p,'w').write(s)

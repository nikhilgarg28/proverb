import sys,shutil,subprocess,os
from concurrent.futures import ThreadPoolExecutor
src=open('/tmp/arc2/std/arcs.prvb').read()
M=[('release too weak','fetch_sub(p, 1, Release {}, &nothing','fetch_sub(p, 1, Relaxed {}, &nothing'),
('last without fence','fence_acquiring(Acquire {}, more)','acquired(more)'),
('not last takes','if old == 1 {\n        (l, d, old, fence','if old == 2 {\n        (l, d, old, fence'),
('upgrade relaxed','compare_exchange(p, old, new, Acquire {}, Relaxed {}','compare_exchange(p, old, new, Relaxed {}, Relaxed {}'),
('upgrade from zero','if old == 0 { return Option::None }','if old == 5 { return Option::None }'),
('upgrade by two','let new = old + 1;','let new = old + 2;'),
('clone by two','fetch_add(p, 1, Relaxed {}','fetch_add(p, 2, Relaxed {}'),
('count down by two','fetch_sub(p, 1, Release {}','fetch_sub(p, 2, Release {}')]
def run(i):
    n,a,b=M[i]; assert src.count(a)==1,(n,src.count(a))
    d=f'/tmp/arcmut/s{i}'; shutil.copytree('/tmp/arc2/std',d,dirs_exist_ok=True)
    open(d+'/arcs.prvb','w').write(src.replace(a,b))
    r=subprocess.run(['/home/user/m4/compiler/target/debug/proverb','check','--std',d,'e.prvb'],capture_output=True,text=True)
    o=[l for l in (r.stdout+r.stderr).splitlines() if l.startswith('error') or l.strip().startswith('-->')][:2]
    return n+': '+('REFUSED ' if r.returncode else 'ACCEPTED ')+' '.join(o)
with ThreadPoolExecutor(3) as ex:
    for l in ex.map(run,range(len(M))): print(l[:260],flush=True)

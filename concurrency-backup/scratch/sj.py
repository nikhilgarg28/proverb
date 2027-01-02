import sys,re,shutil,subprocess
src='/home/user/mu/std'
def variant(name,f):
    d=f'/tmp/w10/sj/{name}'; shutil.rmtree(d,ignore_errors=True); shutil.copytree(src,d)
    for p in ('thread.prvb','thread_impl.prvb'):
        t=open(f'{d}/{p}').read(); n=f(t); assert n!=t or p, p; open(f'{d}/{p}','w').write(n)
    shutil.copy('/tmp/w10/one/a.prvb',f'/tmp/w10/sj/{name}.prvb')
    return subprocess.Popen(f'mkdir -p /tmp/w10/sj/r{name}; cp /tmp/w10/one/a.prvb /tmp/w10/sj/r{name}/a.prvb; PROVERB_CACHE_DIR=/tmp/w10/sj/c{name} timeout 250 /home/user/mu/compiler/target/debug/proverb check --std {d} /tmp/w10/sj/r{name}/a.prvb 2>&1 | grep -E "^error|Checked" -A9 | head -20',shell=True,stdout=subprocess.PIPE,text=True)
g="Result::Err(back) => back.0 === snap!(job) && back.1 === snap!(given),"
vs={
 'nogives':lambda t:t.replace(g,"Result::Err(_) => true,"),
 'job':lambda t:t.replace(g,"Result::Err(back) => back.0 === snap!(job),"),
 'whole':lambda t:t.replace(g,"Result::Err(back) => back === snap!((job, given)),"),
}
ps={k:variant(k,f) for k,f in vs.items()}
for k,p in ps.items(): print('==',k); print(p.communicate()[0])

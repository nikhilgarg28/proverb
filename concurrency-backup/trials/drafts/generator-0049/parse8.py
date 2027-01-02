import json,subprocess,os,re
P='/home/user/proverb/compiler/target/debug/proverb'
for n in ('allocator-shares-an-arena.accept','allocator-without-what-it-needs.reject','allocator-and-its-source-in-one-vector.accept','generic-allocator.accept','generic-allocator-needs-left-out.reject','generic-allocator-without-needs.accept'):
    q=f'/tmp/parse49/{n}.prvb'; open(q,'w').write(json.load(open(f'/home/user/rfc0049/litmus-packages/drop-contracts/{n}.json'))['files']['app/main.prvb'])
    r=subprocess.run([P,'check',q],capture_output=True,text=True,timeout=100); o=r.stdout+r.stderr
    print('==',n); print('\n'.join(l for l in o.splitlines() if re.match(r'error|  -->',l))[:1500])

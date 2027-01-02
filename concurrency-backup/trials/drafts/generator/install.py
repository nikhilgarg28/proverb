import json,os,re
os.chdir('/home/user/proverb')
R=json.load(open('/tmp/gen/rows.json'))
N={'0134':('0134-threads-and-shared-memory','134-proposed-threads'),'0150':('0150-waiting-and-fibers','150-proposed-waiting-and-fibers'),'0151':('0151-runtimes-io-and-simulation','151-proposed-runtimes-and-io')}
for n,(doc,ch) in N.items():
    s=open(f'/tmp/gen/rfc/{n}.md').read()
    rules=re.findall(r'^r\[(.+?)\]',open(f'spec/{ch}.md').read(),re.M)
    for r in rules: assert open(f'spec/{ch}.md').read().count(f'r[{r}]')==1,r
    rows='\n'.join(f"| `{r}` | "+(', '.join(f'`{e}`' for e in sorted(R[n].get(r,[]))) or 'none')+' |' for r in rules)
    assert '{{rules}}' in s
    open(f'design/rfcs/{doc}.md','w').write(s.replace('{{rules}}',rows))

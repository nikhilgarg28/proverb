from pathlib import Path
import json
here=Path(__file__).resolve().parent
old=here.parent/'origins'
def rows(f):
    return {r['package']:r for r in map(json.loads,f.read_text().splitlines())}
assert __debug__
changes=[]
for group,size in [('original',204),('current',204),('repairs',127)]:
    a,b=[rows(x/(group+'.jsonl')) for x in (old,here)]
    assert a.keys()==b.keys() and len(a)==size
    for name,r in a.items():
        current=b[name]
        assert r['sha256']==current['sha256'] and (old/group/name).read_bytes()==(here/group/name).read_bytes()
        assert current['revision'].startswith('39f8bacea')
        assert r['exit']==current['exit']
        if r['diagnostic']!=current['diagnostic']:
            changes.append((group,name))
            print(group,name,current['diagnostic'],sep='\n')
    print(group,size,'identical inputs and verdicts')
assert not changes, changes

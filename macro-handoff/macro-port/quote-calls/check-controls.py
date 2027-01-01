import gzip
import json,sys
from pathlib import Path
assert __debug__
def check(d,mode,kind):
    records=list(map(json.loads,gzip.open(d/(kind+'-'+mode+'.jsonl.gz'),'rt')))
    assert len(records)==7
    wants=[42,43,37,43,42,123,42] if kind=='methods' else [42,None,42,None,42,None,42]
    for r,want in zip(records,wants,strict=True):
        assert r['revision']==(d/'revision').read_text().strip()
        assert r['verify']==(mode=='verify')
        assert r['spares']==(3000 if mode=='large' else 64)
        errors=[e for e in r['events'] if e.get('severity')=='error']
        if want:
            assert not errors and r['got']==[want],r['edit']
        else:
            assert not r['got']
            err,=errors
            assert err['code']=='P0312' and 'no longer establishes' in err['message']
            p=err['primary']
            req,=err['related']
            assert (p['line'],p['column'],p['end_column'])==((9,79,96) if r['edit']=='moved' else (9,78,95)),p
            assert (req['line'],req['column'],req['label'])==(15,10,'implementation requested here')
            assert err['file']==req['file'] and err['file'].endswith('lib.prvb')
        visits=[s['visited'] for s in r['stages'] if s['stage']=='resident-bodies']
        print(d,mode,kind,r['edit'],visits)
for name in sys.argv[1:]:
    for mode in ['live','verify','restart']:
        for kind in ['methods','proof']:
            check(Path(name),mode,kind)
    check(Path(name),'large','methods')

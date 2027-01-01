from pathlib import Path
import sys,os,subprocess,json
here=Path(__file__).resolve().parent
for name,flags in [('live',['live']),('verify',['live','--verify']),('restart',['restart'])]:
    path=here/(name+'.jsonl')
    with path.open('w') as f:
        subprocess.run([sys.executable,'-B',here.parent/'trait-loop/subject_probe.py',*flags,'--spares','64'],stdout=f,check=True)
    rows=list(map(json.loads,path.read_text().splitlines()))
    assert len(rows)==6
    for row,line in zip(rows,[None,9,11,None,9,None]):
        assert row['revision']==os.environ['TRIAL_REV']
        if line is None:
            assert row['got']==[43]
            print(name,row['edit'],43)
        else:
            err,=[e for e in row['events'] if e.get('severity')=='error']
            loc=err['primary']
            assert err['code']=='P0271' and err['message']=='field witness belongs to another subject',err
            assert (loc['line'],loc['column'])==(line,22),err
            print(name,row['edit'],err['code'],loc['line'],loc['column'])

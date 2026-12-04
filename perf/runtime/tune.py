#!/usr/bin/env python3
"""Measure alternate algorithms; selection is confirmed by a fresh full run."""
import hashlib
import json
from pathlib import Path
import random
import statistics
import sys
import time
import run

proverb=Path(sys.argv[1]).resolve()
initial=json.loads((run.HERE/'results.json').read_text())
cpu=initial['cpu']
run.prepare_reference()
records=[]
for source in sorted((run.HERE/'candidates').iterdir()):
    if source.suffix not in {'.c','.rs','.prvb'}:continue
    algorithm=source.stem.split('-')[0]
    configs=['proverb-dev','proverb-release'] if source.suffix=='.prvb' else ['c'] if source.suffix=='.c' else ['rust','rust-checked']
    for config in configs:
        name=source.stem+'-'+config
        obj=run.BUILD/(name+'.candidate.o');exe=run.BUILD/(name+'.candidate')
        if config=='c':cmd=['cc','-std=c11','-O3','-march=x86-64','-fPIC','-c',source,'-o',obj]
        elif config.startswith('rust'):
            obj=obj.with_suffix('.a')
            cmd=['rustc','--edition=2024','--crate-type=staticlib','-Copt-level=3','-Ctarget-cpu=x86-64','-Cpanic=abort','-Ccodegen-units=1','-Crelocation-model=pic',f"-Coverflow-checks={'on' if config=='rust-checked' else 'off'}",source,'-o',obj]
        else:cmd=[proverb,'build',source,'--profile','release' if config.endswith('release') else 'dev','--backend','llvm' if config.endswith('release') else 'cranelift','--emit=obj','-o',obj]
        run.command(cmd,timeout=120)
        run.command(['cc','-O3',run.BUILD/'harness.o',obj,'-ldl','-lpthread','-lm','-o',exe])
        checks={'fibonacci':range(47),'ackermann':range(13),'collatz':[0,1,2,3,10,100,1000,10000]}[algorithm]
        for n in checks:
            assert int(run.command(['taskset','-c',cpu,exe,'--one',n]).stdout)==run.reference(algorithm,n)
        n=run.BASE[algorithm];expected=[run.reference(algorithm,n-i) for i in range(4)]
        def measure(calls):return json.loads(run.command(['taskset','-c',cpu,exe,calls,n,*expected],timeout=120).stdout)
        calls=4
        while True:
            trial=measure(calls)
            if trial['seconds']>=.1:break
            calls=max(calls+4,int(calls*min(16,.1/max(trial['seconds'],1e-9))/4+1)*4)
        records.append({'name':name,'source':str(source.relative_to(run.HERE)),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'config':config,'algorithm':algorithm,'commands':[list(map(str,cmd))], 'calls':calls,'input':n,'expected':expected,'exe':str(exe),'samples':[]})
rng=random.Random(735)
for r in range(5):
    order=records.copy();rng.shuffle(order)
    for j in order:
        s=json.loads(run.command(['taskset','-c',cpu,j['exe'],j['calls'],j['input'],*j['expected']],timeout=120).stdout)
        s['round']=r+1;j['samples'].append(s)
for j in records:
    j['median_ns']=statistics.median(s['seconds']*1e9/s['calls'] for s in j['samples']);del j['exe'];print(j['name'],round(j['median_ns'],2),flush=True)
(run.HERE/'tuning.json').write_text(json.dumps({'cpu':cpu,'rounds':5,'initial_results':[{k:j[k] for k in ['algorithm','variant','config','median_ns']} for j in initial['results']],'candidates':records},indent=2)+'\n')

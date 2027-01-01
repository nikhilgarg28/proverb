from pathlib import Path
import sys,os,json
from run import execute
here=Path(__file__).resolve().parent
driver=Path(os.environ['PROBE_LABEL'])
for subject in ['S','bool']:
    source=(here.parent/f'scaling/helper-False-{subject}.prvb').read_text()
    for mode in ['unused','registered','used','dormant','no_fields','reversed']:
        code=source
        if mode in ('unused','registered'):code=code.split('#[derive(Read)]')[0]+code.split('data: u32 }')[1]
        if mode=='unused':code=code.replace('derive Read using read;','')
        if mode=='dormant':code=code.replace('if f.name == "data"', 'if f.name == "absent"')
        if mode=='no_fields':code=code.replace('skip: bool, data: u32','')
        if mode=='reversed':code=code.replace('fn checked<S>', 'fn checked<X,S>').replace(f'checked<{subject}>(f);',f'checked<S,{subject}>(f);')
        r=execute('app',{'app/main.prvb':code},driver/'trial-jit',driver/'root',mode)
        print(subject,mode,r['exit'],[(e['code'],e['title'],e['line'],e['col']) for e in r['errors']],flush=True)

. /tmp/runs3/env.sh; export PROVERB_DAEMON_IDLE=0; cd /tmp/w10/tc
for f in ${@:-*.prvb}; do echo "=== $f"; mkdir -p d-$f; python3 - $f <<'P'
import sys,re
s=open(sys.argv[1]).read(); h,b=s.split('\n\n',1)
def f(m):
    n=[x for x in m.group(2).split(', ') if re.search(r'\b'+x+r'\b',b) or x=='IntoBytes' and ('transmute' in b or '.view()' in b)]
    return f'use {m.group(1)}::{{{", ".join(n)}}};' if len(n)>1 else (f'use {m.group(1)}::{n[0]};' if n else '')
h=re.sub(r'use ([\w:]+)::\{([^}]*)\};',f,h)
h='\n'.join(l for l in h.split('\n') if l and not (l.startswith('use std') and not re.search(r'\b'+l[:-1].split('::')[-1]+r'\b',b)))
open('d-'+sys.argv[1]+'/a.prvb','w').write(h+'\n\n'+b)
P
timeout 60 /home/user/ct/compiler/target/debug/proverb check d-$f/a.prvb 2>&1 | head -16; done

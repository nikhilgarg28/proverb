import sys,json
sys.path.insert(0,'/tmp/gen')
from common import emit
import t134,t150,t151
try: un=set(open('/tmp/gen/unparsed.txt').read().split())
except FileNotFoundError: un=set()
R={}
R['0134']=emit('threads','0134','issues/threads-and-shared-memory.md',t134.C,un)
R['0150']=emit('fibers','0150','issues/waiting-and-fibers.md',t150.C,un)
R['0151']=emit('runtimes','0151','issues/runtimes-io-and-simulation.md',t151.C,un)
json.dump(R,open('/tmp/gen/rows.json','w'),indent=1)
print({k:(len(v)) for k,v in R.items()}, len(t134.C),len(t150.C),len(t151.C))

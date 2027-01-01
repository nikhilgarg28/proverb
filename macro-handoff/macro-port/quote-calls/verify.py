import json,os
from pathlib import Path
base=Path('../flow')
for group,n in [('original',204),('current',204),('repairs',127)]:
 def index(folder):
  return {r['package']:r for r in map(json.loads,(folder/(group+'.jsonl')).read_text().splitlines())}
 a,b=index(base),index(Path('.'))
 assert a.keys()==b.keys() and len(b)==n
 for k in b:
  assert b[k]['revision']==os.environ['BASELINE_REVISION']
  for field in ['sha256','exit','diagnostic','errors']:
   assert a[k][field]==b[k][field],(group,k,field)
 print(group,n,'unchanged, including diagnostics')

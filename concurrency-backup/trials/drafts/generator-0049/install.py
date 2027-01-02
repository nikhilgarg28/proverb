import json,os,re
os.chdir('/home/user/rfc0049')
R=json.load(open('/tmp/gen49/rows.json'))
s=open('/tmp/gen49/rfc/0049.md').read()
rules=re.findall(r'^r\[(.+?)\]',open('spec/49-proposed-drop-contracts.md').read(),re.M)
assert set(R)<=set(rules),set(R)-set(rules)
rows='\n'.join(f"| `{r}` | "+(', '.join(f'`{e}`' for e in sorted(R.get(r,[]))) or 'none')+' |' for r in rules)
rv=open('/tmp/gen49/rfc/review.md').read().strip() if os.path.exists('/tmp/gen49/rfc/review.md') else 'Reviews: two of the first versions, on 2026-12-10. This text has not been reviewed yet.'
open('design/rfcs/0049-drop-contracts.md','w').write(s.replace('{{rules}}',rows).replace('{{review}}',rv))

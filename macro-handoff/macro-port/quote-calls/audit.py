from pathlib import Path
import re,sys
root=Path(__file__).resolve().parent
lean={name:result for name,result,count,helpers in map(str.split,(root/'lean.log').read_text().splitlines())}
before={a:b for a,b,*_ in map(str.split,(root/'rust.log').read_text().splitlines())}
def matrix(name):
 s=(root/name).read_text()
 assert 'test result: ok.' in s
 out={}
 for f,count,block in re.findall(r'CASE (\S+) (\d+)\n(.*?)(?=CASE |\Z)',s,re.S):
  errs=re.findall(r'error\[(P\d+)\]: (.*?)\n\s*--> .*?:(\d+):\d+',block)
  assert len(errs)==int(count) and len(errs)<=1 and f not in out
  if errs: assert errs[0][1]=='a declaring macro depends on a generated method in this package'
  out[f]=','.join(code+'@'+line for code,msg,line in errs) or 'ok'
 return out
assert len(lean)==31 and lean.keys()==before.keys()
for file,actual in [('before',before)]+[(name,matrix(name)) for name in sys.argv[1:]]:
 assert actual.keys()==lean.keys()
 bad=[f for f in sorted(lean) if actual[f].split('@')[0]!=lean[f].split('@')[0]]
 wrong=[f for f in sorted(lean) if actual[f]!=lean[f] and f not in bad]
 print(file,len(lean)-len(bad),'agree on code,',len(lean)-len(bad)-len(wrong),'also match line')
 for f in bad+wrong:print(' ',f,actual[f],lean[f])
 if file=='matrix2.log':assert not bad+wrong

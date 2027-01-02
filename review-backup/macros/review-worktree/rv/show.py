import re,sys
a,_,z=open(sys.argv[1]).read().partition('=== enums')
d={}
for b in re.split(r'(?m)^(?=##### )',a)[1:]: d[b.split('\n')[0].split()[1]]=b.rstrip()
print("OK:",[k[:-5]+":"+v.split('\n')[0].split()[-1] for k,v in sorted(d.items()) if 'exit 43 ' in v.split('\n')[0]])
for k,v in sorted(d.items()):
    if 'exit 43 ' not in v.split('\n')[0]: print(v[:620])
print("=== enums"+z)

import json,re,subprocess,concurrent.futures as cf
P='/home/user/proverb/compiler/target/debug/proverb'
def norm(s):
    s=re.sub(r'\|<\w+(, \w+)*>\|','||',s); s=re.sub(r'\bimport c "','use "',s)
    s=re.sub(r'\[mut (\w+)\]',r'[\1]',s)
    s=re.sub(r'(\w)<(\w+)>\(',r'\1(',s)
    s=re.sub(r'\bneeds\(([^()]*)\) \{',lambda m:m.group(0),s)
    return s
def one(k):
    d=json.load(open('/home/user/proverb/litmus-packages/'+k+'.json')); s=norm(d['files']['app/main.prvb'])
    f=k.replace('/','_')+'.prvb'; open(f,'w').write(s)
    r=subprocess.run([P,'run',f],capture_output=True,text=True,timeout=60); o=r.stdout+r.stderr
    m=re.findall(r'^error.*(?:\n.*){0,4}',o,re.M)
    return k,m[0] if m else 'ok'
with cf.ThreadPoolExecutor(4) as ex:
    for k,m in ex.map(one,open('/tmp/gen/unparsed.txt').read().split()):
        print(k,'=>',m.replace('\n',' | ')[:230])

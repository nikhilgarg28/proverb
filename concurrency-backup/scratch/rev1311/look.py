import json,glob
n=0
for f in sorted(glob.glob('/home/user/cells/litmus-chapter13/*.accept.json')):
    p=json.load(open(f))['program']
    for i in p.get('impls',[]):
        if i.get('assocTys') and not i['typeParams']:
            t=[t for t in p['traits'] if t['name']==i['trait']]
            s=json.dumps(p['bodies'])+json.dumps(p['fns'])
            if t and '"assoc"' in s:
                print(f.split('/')[-1]); print(json.dumps(i)); print(json.dumps(t[0])); k=s.index('"assoc"'); print(s[k-5:k+300]); n+=1; break
    if n: break

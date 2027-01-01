from run import here,json,source
old=here.parent/'origins'
for group in ('original','current','repairs'):
    def rows(root):
        return {r['package']:r for r in map(json.loads,(root/(group+'.jsonl')).read_text().splitlines())}
    a,b=rows(old),rows(here)
    assert a.keys()==b.keys()
    print(group,len(a))
    for name,row in a.items():
        other=b[name]
        assert row['sha256']==other['sha256'] and source(old/group/name)==source(here/group/name)
        if row['exit']!=other['exit']:print('verdict',name,row['exit'],other['exit'])
        if row['errors']!=other['errors']:
            print('diagnostic',name,row['errors'],other['errors'])

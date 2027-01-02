import json,collections,re
R=[r for r in json.load(open('blanket.json')) if r['cls']!='spec']
def term(r):
    # bounds only on the receiver, naming only what the header names
    head=set([r['me']])|set(re.findall(r'"v", "([^"]+)"',r['targs']))
    bad=None
    for b in r['bounds']:
        k,v=b.split(': ',1)
        if k.startswith('for'): return 'hr'
        if k!=r['me']:
            return 'projection' if '::' in k else ('larger' if r['me'] in k.split() else 'otherparam')
        w=set(re.findall(r'\b\w+\b',v))
        free=(w&set(r['params']))-head
        if free: bad='freeparam'
        if re.search(r'\b(%s) ::'%'|'.join(map(re.escape,r['params'])),v): bad='projection'
    return bad or 'ok'
def group(r):
    if r['cls'] in('sole','header'): return r['cls']+('/free' if not r['bounds'] else '/bounded')
    rb=' '.join(v for k,v in r['rawb'].items())
    if re.search(r'\bFn(Mut|Once)?\b',rb): return 'over/closure'
    if 'FnPtr' in rb: return 'over/fnptr'
    if all(o[0]!=r['crate'] for o in r['ov']): return 'over/only-downstream'
    return 'over/sized' if r['cls']=='sized' else 'over/other'
for nm,f in(('std',lambda r:r['crate']=='std'),('crates',lambda r:r['crate']!='std'),('crates minus typenum,zerocopy',lambda r:r['crate'] not in('std','typenum','zerocopy')),('all',lambda r:True),('all minus t,z',lambda r:r['crate'] not in('typenum','zerocopy'))):
    X=[r for r in R if f(r)]; n=len(X); c=collections.Counter(map(group,X))
    print(nm,n,'crates',len({r['crate'] for r in X})); 
    for k,v in sorted(c.items()): print('   ',k,v,'%.0f%%'%(100*v/n))
    t=collections.Counter(term(r) for r in X if r['cls'] in('sole','header')); print('    term of sole+header:',dict(t))
print('over/other:'); 
for r in R:
    if group(r) in('over/other','over/only-downstream','over/sized'): print('  ',group(r),r['crate'],r['trait'],r['head'][:80],'| with',[o for o in r['ov']][:3] if r['nov']<25 else r['nov'])
print('not-ok term:')
for r in R:
    if r['cls'] in('sole','header') and term(r)!='ok': print('  ',term(r),r['crate'],r['head'][:130])

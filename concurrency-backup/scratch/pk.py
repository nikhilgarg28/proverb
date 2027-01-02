import json,sys,os,subprocess,re,glob
tool=sys.argv[1]
for f in sorted(glob.glob(sys.argv[2])):
    d=json.load(open(f)); w='/tmp/w10/pkx'; subprocess.run(['rm','-rf','/tmp/w10/pkx']); os.makedirs(w)
    for n,t in d['files'].items():
        p=w+'/'+n; os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t if isinstance(t,str) else json.dumps(t))
    main=[n for n in d['files'] if n.endswith('.prvb')]
    r=subprocess.run([tool,'check']+([] if any(n.endswith('.toml') for n in d['files']) else [w+'/'+main[0]]),cwd=w+'/'+d.get('entry','.'),capture_output=True,text=True)
    o=r.stdout+r.stderr
    if 'P0903' in o: print(o[:500]); sys.exit()
    print(os.path.basename(f),r.returncode,sorted(set(re.findall(r'^error\[(\w+)\]',o,re.M))),'| want',{k:v for k,v in d.items() if k in('verdict','expect','errors','error')})

import json,subprocess,os,sys
d=json.load(open(sys.argv[2])); w='/tmp/w10/pkz'; subprocess.run(['rm','-rf','/tmp/w10/pkz'])
for k,t in d['files'].items():
    p=w+'/'+k; os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w').write(t if isinstance(t,str) else json.dumps(t))
r=subprocess.run([sys.argv[1],'check'],cwd=w+'/'+d.get('entry','.'),capture_output=True,text=True,env={**os.environ,'PROVERB_DAEMON_IDLE':'0'})
print((r.stdout+r.stderr)[:3500])

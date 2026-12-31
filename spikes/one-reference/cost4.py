import subprocess,re,os,statistics
P='../pv/compiler/target/release/proverb'
env=dict(os.environ,PROVERB_DAEMON_IDLE='0')
def run(f):
    r=subprocess.run([P,'check','--no-cache','--threads','1','--timings',f+'.prvb'],env=env,capture_output=True,text=True); o=r.stdout+r.stderr
    assert r.returncode==0,(f,o[-500:])
    return [float(re.search(rf'{x}\s+([\d.]+) ms',o)[1]) for x in ('chapter13-frontend','chapter13-check','total')]
fs=['none','amp1000','ref1000','refq1000','c0','c10']; t={f:[] for f in fs}
run('none')
for k in range(6):
    for f in (fs if k%2 else fs[::-1]): t[f].append(run(f))
for f in fs:
    print(f, *['%s %.0f (%.0f to %.0f) us;'%(n,statistics.median(c)/3,min(c)/3,max(c)/3) for n,c in zip(('make','check','total'),zip(*t[f]))])

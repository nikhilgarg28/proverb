import re,subprocess,sys
src=open(sys.argv[1]).read(); parts=re.split(r"(?m)^(?=pub logic fn )",src)
pre="".join(open(x).read() for x in sys.argv[2:])
def ok(n):
    open("std/claims.prvb","w").write(pre+"".join(parts[:n])); return "error" not in subprocess.run(["bash","run.sh","3","4"],capture_output=True,text=True).stdout
lo,hi=1,len(parts)
while hi-lo>1:
    m=(lo+hi)//2
    if ok(m): lo=m
    else: hi=m
print(parts[hi-1][:1500])

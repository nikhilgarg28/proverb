import re,subprocess,os,sys
s=open(sys.argv[1]).read(); tool=sys.argv[2]
i=s.index("\nfn ")+1; head=s[:i]
for x in re.split(r'\n(?=fn )',s[i:]):
    n=re.match(r'fn (\w+)',x).group(1); x=head+x+"\nfn main() {}\n"
    q=f'/tmp/w10/mx/rf_{n}.prvb'; open(q,'w').write(x)
    line=[k+1 for k,l in enumerate(x.split("\n")) if '//~' in l][0]; want=re.search(r'error\[(\w+)\]',x).group(1)
    o=subprocess.run(['bash',tool,q],capture_output=True,text=True,env={**os.environ,'N':'90'}).stdout
    got=re.findall(r'^error\[(\w+)\].*\n.*?:(\d+):',o,re.M); good=got==[(want,str(line))]
    print("ok " if good else "BAD",n,want,line,got, "" if good else o[o.find("error["):][:600])

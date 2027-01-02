import json,os,sys
ROOT='/home/user/proverb/litmus-packages'
MAN='manifest-version = 1\n[package]\nname = "app"\nversion = "0.1.0"\n[lib]\npath = "main.prvb"\n'
SYNTAX={'closure-parameter-without-a-list'}
def emit(topic,rfc,issue,cases,unparsed):
    d=f'{ROOT}/{topic}'; os.makedirs(d,exist_ok=True); rows={}
    for name,verdict,q,rules,src,*err in cases:
        c={"question":q,"spec":sorted(rules.split()),"rfc":rfc,"issue":issue,"entry":"app",
           "files":{"app/Proverb.toml":MAN,"app/main.prvb":src.strip('\n')+'\n'}}
        key=f'{topic}/{name}.{verdict}'
        if key in unparsed: c["unparsed"]={"app/main.prvb":f"RFC {rfc}: the example uses syntax that is not parsed yet; this is paper source."}
        if verdict=='reject': c["error"]={"path":"app/main.prvb","contains":err[0],**({"stage":"syntax"} if name in SYNTAX else {})}
        with open(f'{d}/{name}.{verdict}.json','w') as f: f.write(json.dumps(c,indent=2,ensure_ascii=False)+'\n')
        for r in rules.split(): rows.setdefault(r,[]).append(f'litmus-packages/{topic}/{name}.{verdict}.json')
    return rows

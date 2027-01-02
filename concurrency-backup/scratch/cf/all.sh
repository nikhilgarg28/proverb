cd /tmp/w10/cf; ls ${1:-f/*.prvb} | xargs -P4 -n1 sh -c 'sh run.sh $0 4' > out.txt 2>&1
python3 - <<'P'
import re
b=re.split(r'(?m)^== ',open('/tmp/w10/cf/out.txt').read())[1:]
ok=[x.split(":")[0] for x in b if "Checked" in x and "error" not in x]
print('OK',len(ok),*sorted(ok)); 
for x in b:
    if x.split(':')[0] not in ok: print('==',x.strip())
P

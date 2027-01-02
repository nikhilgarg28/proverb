# $1: a file of functions to check alone, with the cell module's private parts
cd /home/user/cells; python3 - "$1" <<'P'
import sys
s=open('/tmp/w10/ci.bak').read()
t=open(sys.argv[1]).read()
s=s.replace("        made(v)\n","        loop {}\n")+t
open('std/cell_impl.prvb','w').write(s)
P
N=14 /tmp/w10/ckc.sh /tmp/w10/ct/a.prvb

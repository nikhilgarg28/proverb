cd /home/user/cells; cp /tmp/w10/ci.bak std/cell_impl.prvb; printf '%s\n' "$1" >> std/cell_impl.prvb; echo "== $1"; N=9 /tmp/w10/ckc.sh /tmp/w10/ct/a.prvb

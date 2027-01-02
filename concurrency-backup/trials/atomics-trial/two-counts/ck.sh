cd /tmp/arc2; cat c1.txt c2.txt c3.txt c4.txt m1.txt m2.txt m3.txt m4.txt > std/claims.prvb; bash run.sh 14 60 | sed 's/^Shell.*//'

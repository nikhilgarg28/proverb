cd /tmp/w10
(bash suite.sh 'proverb-(types|resolve|codegen|backend|c-headers|diag|fmt|intern|layered|package|std|store|syntax|sysroot|target|typed|unify|work)/' 2 > s1.txt 2>&1) &
(bash suite.sh 'proverb-(core|erase|elab)/' 2 > s2.txt 2>&1; bash suite.sh 'proverb-(driver)/' 2 > s3.txt 2>&1) &
wait
bash suite.sh 'proverb-testkit/' 4 > s4.txt 2>&1
bash suite.sh 'xtask/' 4 > s5.txt 2>&1

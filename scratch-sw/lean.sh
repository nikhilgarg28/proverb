cd lean; lake build reference 2>&1 | grep -a "^error\|^Build\|Some req" -A12 | head -120

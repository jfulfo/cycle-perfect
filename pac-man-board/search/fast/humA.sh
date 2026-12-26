A="movies/safe_C9_3337680_coin726.mov 1 9 ev/a49534"; export DIP=C9 PMWAIT=0
for x in "EX=0 -1 a" "EX=0 2 b" "EX=0 3 c" "EX=1 2 d" "EX=0.5 2 e"; do set -- $x; env $1 nice -n 15 ./fast/hum2 $A 3000 $2 720 5 > logs/hA_$3.txt 2>/dev/null; done

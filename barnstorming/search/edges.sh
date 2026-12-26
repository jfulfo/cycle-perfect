#!/bin/sh
# edges.sh STELLA_SO ROM TRIES: contact edges in Stella against our emulator, three seeds side by side; see edges.c. Give full paths.
set -e; cd "$(dirname "$0")"; H=${H:-../tools/tables}; L=../local; D=$L/edges; rm -rf $D; mkdir -p $D
gcc -O3 -march=native -w -I$H -o $L/edges_gen edges.c; gcc -O2 -w -I$H -o $L/stella_check stella_check.c -ldl
for s in 1 2 3; do $L/edges_gen "$2" $D "$3" $s > $D/gen$s.txt & done; wait
echo "barn combinations (x 57-59, height 98-122, propeller phase) reached: $(cat $D/cover*.txt | grep barn | sort -u | wc -l) of 225"
echo "windmill combinations (x 25-27, height 55-62, both phases) reached: $(cat $D/cover*.txt | grep mill | sort -u | wc -l) of 216"
echo "barn x/height pairs with a missing phase:"; cat $D/cover*.txt | sort -u | awk '$1=="barn"{n[$2" "$3]++} END{for(x=57;x<60;x++)for(y=98;y<123;y++)if(n[x" "y]<3)printf " %d/%d(%d)",x,y,n[x" "y];print ""}'
bad=0; n=0; fr=0
for f in $D/*.input; do l=$($L/stella_check "$1" "$2" $f 20 2>/dev/null | tail -1); n=$((n+1)); g=${l#*emulator: }; g=${g%%,*}; b=${l##*: }; fr=$((fr+g)); [ "$b" = 0 ] || { bad=$((bad+1)); echo "$f: $l"; }; done
echo "$n movies played in Stella, $fr frames equal in all 28 watched bytes, $bad movies with any difference"

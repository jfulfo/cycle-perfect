#!/bin/bash
# cull.sh MARGIN: islands more than MARGIN frames behind the best of their level start again from the best
for l in 1 2 3 4 5 6 7 9 10 11 12 14 15 19; do b=$(cut -d' ' -f1 lv/best$l.txt); for i in 0 1 2 3 4 5; do n=$(($(stat -c %s isl/$l.$i.mov)/2)); [ $n -gt $((b+$1)) ] && ( flock 9; cp lv/best$l.mov isl/$l.$i.mov ) 9>isl/lock; done; done

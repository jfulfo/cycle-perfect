#!/bin/bash
# cross.sh: tries the best play of every level on every other level with the same Pac-Man speed
for g in "2 3 4" "5 6 7 9 10 11 12 14 15"; do for a in $g; do for b in $g; do [ $a != $b ] && ./keep.sh $b lv/best$a.mov "play of level $a"; done; done; done; ./keep.sh 17 lv/best19.mov "play of 19"; ./keep.sh 19 lv/best17.mov "play of 17"

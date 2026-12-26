#!/bin/bash
# final.sh OUT.mov: builds the whole game from the best boards
export DIP=CD; b6=$(for i in 0 1 2 3 4 5 6 7; do echo "$(stat -c %s i6/$i.mov) i6/$i.mov"; done | sort -n | head -1 | cut -d' ' -f2); cp $b6 data/L6b.mov; ./chain256 data/L256.bin tmp/c.mov data/B1.mov data/B2.mov data/B3.mov data/B4.mov data/B5.mov data/L6b.mov | tail -1
declare -A eq=([8]=7 [13]=12 [16]=15 [18]=15 [20]=19); { for l in $(seq 1 20); do echo "$l lv/best${eq[$l]:-$l}.mov"; done; for l in $(seq 21 255); do echo "$l data/board_2228.mov"; done; echo "256 data/B1.mov data/B2.mov data/B3.mov data/B4.mov data/B5.mov data/L6b.mov"; } > tmp/list2.txt
./build ${PERFECT:?a whole game to take the start from} $1 tmp/list2.txt

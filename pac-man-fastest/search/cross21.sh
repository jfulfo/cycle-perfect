#!/bin/bash
# cross21.sh: tries every board of p21/ in every clock phase
export DIP=CD; for a in 0 1 2 3 4 5 6 7 8 9; do for h in 0 1 2 3 4 5 6 7 8 9; do t=$(TEN=$h ./chk2 data/L22.bin p21/$a.mov | tail -1 | sed -n 's/points 12600, last dot frame \([0-9]*\),.*/\1/p'); n=$(($(stat -c %s p21/$h.mov)/2)); if [ -n "$t" ] && [ $t -lt $n ]; then cp p21/$a.mov p21/$h.mov; echo "phase $h takes the board of phase $a: $t"; fi; done; done

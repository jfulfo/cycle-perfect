#!/bin/bash
# cull21.sh N: boards of q21/ slower than N start again from the four best starts q21/0-3
for h in $(seq 4 29); do n=$(($(stat -c %s q21/$h.mov)/2)); if [ $n -gt $1 ]; then for a in $((RANDOM%4)) 0 1 2 3; do if TEN=$((h%10)) DIP=CD ./chk2 data/L22.bin q21/$a.mov | grep -q "points 12600"; then ( flock 9; cp q21/$a.mov q21/$h.mov ) 9>q21/lock; break; fi; done; fi; done

#!/bin/bash
# keep.sh LEVEL MOVIE NOTE: takes the movie as the best of the level if it has all points and is faster (emulator check)
l=$1; c=$(DIP=CD ./chk data/L$l.bin $2 | tail -1); T=$(echo "$c" | sed -n 's/.*last dot frame \([0-9]*\),.*/\1/p'); P=$(echo "$c" | sed -n 's/points \([0-9]*\),.*/\1/p'); ( flock 9; w=$(awk -v l=$l '$1==l{print $2}' data/points.txt); b=$(awk '{print $1}' lv/best$l.txt 2>/dev/null || true); if [ "$P" = "$w" ] && [ $T -lt ${b:-99999} ]; then cp $2 lv/best$l.mov; echo "$T $P $c | $3" > lv/best$l.txt; echo "level $l: $T"; fi ) 9>lv/lock

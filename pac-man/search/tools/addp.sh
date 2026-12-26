X=${XFER:-gpu/local/xfer}; F=${FAM:-gpu/local/fam}; PF=movies/nocoin_game/perfect_3333360.mov
for SL in 13 15 16 18; do N=""; for f in $(ls $F/sw_g${SL}_*.mov); do grep -q "$(basename $f)" notes/extra_ghosts.txt || N="$N $f"; done; [ -z "$N" ] && continue
nice -n 8 ./bin/near $SL $N >> notes/nearby_after_event.txt; nice -n 8 ./bin/extra $N >> notes/extra_ghosts.txt
for L in 9 12 13 15 16 18; do nice -n 8 timeout 60 $X $PF $L $SL $N | grep sw_ > .tmp/xgn_$L.txt; cat .tmp/xgn_$L.txt >> .tmp/xf_$L.txt; done; done

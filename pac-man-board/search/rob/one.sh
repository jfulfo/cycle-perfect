# one.sh LEVEL SEED (LEVEL 900: level 9 after the event)
L=$1; S=$2; R=$L; [ $L = 900 ] && R=9; [ -f rob/stop.$L ] && exit; P=rob/p.txt; [ -f rob/p$L.txt ] && P=rob/p$L.txt; D=rob/o/${L}_$S
EVF=l9/ev5.bin timeout 100 ./rob/mnc $D rob/st/$L.mov $P $R 1 $S > /dev/null 2>&1; F=$(ls $D/0*.mov 2>/dev/null | tail -1)
[ -n "$F" ] && { r=$(PMWAIT=0 ./fast/chkl $PERFECT 761 $R $R 20 $F 2>/dev/null); echo "$r" >> rob/r/$L.txt; case "$r" in *"a1 v1 o20 r20 h20"*) touch rob/stop.$L;; *) rm -r $D;; esac; } || rm -rf $D

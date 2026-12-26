# runl.sh LIST LEVEL NSTART OUT PROCS [FIRSTCOIN]
rm -f logs/$4.*; split -n r/$5 $1 logs/$4.p.; for p in logs/$4.p.*; do (DIP=${DIP:-CD} PMWAIT=0 taskset -c 0-17 nice -n 15 ./fast/evat $2 $3 $PERFECT ${6:-720} $p > $p.o 2>/dev/null) & done; wait; cat logs/$4.p.*.o | grep -v '^level' > logs/$4.txt; rm logs/$4.p.*; echo done > logs/$4.done

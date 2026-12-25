#!/bin/sh
# Makes the tables and menu walks in starts/ again, from your ROM and the movie, into .tmp/starts. Not needed for the check: Lean checks the files in starts/ whatever they are.
# The tables come out the same up to the order of lines and the choice of the start that stands for a state. The walks are found by a random search; other walks are just as good.
#   sh tools/make_starts.sh [THREADS]
cd "$(dirname "$0")/.." || exit 1
T=${1:-2}; O=.tmp/starts; rm -rf $O; mkdir -p $O/walks
[ -f rom/tetris.nes ] || { echo "no ROM: put your own dump at rom/tetris.nes"; exit 1; }
g++ -O2 -march=native -w -I emulator -o .tmp/start_states tools/start_states.cpp && g++ -O2 -march=native -w -I emulator -o .tmp/start_walks tools/start_walks.cpp || exit 1
gzip -dc movies/nes-tetris-loop.bin.gz | head -c 100000 > .tmp/begin.bin
# 1. The states after 1 picture (states1.txt), and after 10 pictures for each place and value of the first byte that differs from the mark. Rule 1.
i=0; while [ $i -lt $T ]; do .tmp/start_states rom/tetris.nes 10 1 $i $T $O/part$i > $O/states$i.log & i=$((i+1)); done; wait
cp $O/part0.tab1 $O/states1.txt; i=0; while [ $i -lt $T ]; do cat $O/part$i; i=$((i+1)); done |
  awk '{c[$1]+=$2; if(!($1 in s)) s[$1]=$3" "$4" "$5" "$6} END{for(h in c) print c[h],s[h]}' | sort -k1,1nr -k2,2n -k3 > $O/states2.txt
# 2. One walk through the menus for each of them, into the movie's own state at its picture 400; compared once more at picture 20,000.
head -c 400 .tmp/begin.bin | tail -c 115 > $O/walks/movie_285_400.bin
i=0; while [ $i -lt $T ]; do awk -v i=$i -v p=$T 'NR%p==i' $O/states2.txt > $O/c$i; .tmp/start_walks rom/tetris.nes .tmp/begin.bin 1 -1 0 20000 $O/c$i 400 $((31+i)) $O/walks > $O/walks$i.log & i=$((i+1)); done; wait
echo "$(wc -l < $O/states1.txt) states after 1 picture, $(wc -l < $O/states2.txt) after 10, $(ls $O/walks/p*.bin | wc -l) walks"

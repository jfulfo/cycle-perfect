#!/bin/sh
# The whole search from nothing: builds everything from the game file, searches, prints the result. Start in the project folder, detached:
#   setsid nohup sh tools/repeat.sh local/NAME 2382 14 > local/NAME.log 2>&1 < /dev/null &        about an hour and a half with 4 threads; needs 4.5 GB of memory and 2 GB of disk
# HASHSEED=number: other 64-bit check numbers, the counts must be the same. POKE=file: from a bell with other values (lines with two hexadecimal numbers, cell and value)
export PATH=/usr/local/bin:/usr/bin:/bin; [ -n "$3" ] || exit 1
mkdir -p build local; [ -f local/in1.bin ] || python3 tools/mkpw.py local/in1.bin 680 250 || exit 1 # the buttons from power-on to the bell
g++ -O2 -w -DGENRX -o build/genrx tools/genrx.cpp && build/genrx local/in1.bin build/fastrx.inc 200000 1 || exit 1
for t in edges count3 clos2; do g++ -O3 -march=native -w -DFASTRX -I build -pthread -o build/${t%[23]}4 tools/$t.cpp || exit 1; done
echo "commit $(git rev-parse --short HEAD 2>/dev/null || echo none), changed files: $(git status --short src tools 2>/dev/null | wc -l)"
rm -f $1all.hit $1all.kd $1all.kn $1all.rs $1all.res $1all.tab $1all.cur $1all.round $1all.log $1all.part $1all.smp
sh tools/closall.sh $1all 27 4 || exit 1        # all hit states, all falls, all states after counts
exec sh tools/go.sh "$1" "$2" "$3" $1all

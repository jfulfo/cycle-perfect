#!/bin/sh
# builds everything into build/ ; start in the folder search. The game is read from ../../roms/punchout.nes or from the file named in ROM.
# build/fastrx.inc is made from the game and holds parts of it: do not pass it on.
set -e
mkdir -p build local
python3 tools/mkpw.py local/tyson.in 700 250
g++ -O2 -w -DGENRX -o build/genrx tools/genrx.cpp
build/genrx x build/fastrx.inc 60000 1
for t in bfs bfs_vb realfollow reline; do g++ -O2 -march=native -w -pthread -DFASTRX -I build -o build/$t tools/$t.cpp; done
for t in snap tasfights rushko2 tail publine menus cleanline realbeam linecheck between countluck endphase endluck afterhit stay simall rxall keyall canonall ramcmp simvs; do g++ -O2 -march=native -w -pthread -o build/$t tools/$t.cpp; done

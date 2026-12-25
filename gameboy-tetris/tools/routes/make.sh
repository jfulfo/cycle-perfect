#!/bin/sh
# Makes tables/edges.txt and tables/cover.txt again from your own ROM and compares them with the files in this repository.
# Needs gcc and python3. Nothing here has to be trusted: Lean checks every line of the tables.
#   sh tools/routes/make.sh [THREADS]
cd "$(dirname "$0")/../.." || exit 1
mkdir -p build/routes
gcc -O2 -march=native -w -pthread -Itools/routes tools/routes/graph.c tools/routes/gbx.c -o build/routes/graph || exit 1
# waits of up to 2,300 frames; 8 different phases for the first wait
build/routes/graph rom/tetris.gb movies/tetris-loop.gbfm build/routes/graph.txt 2300 "${1:-4}" 0 8 || exit 1
python3 tools/routes/leandata.py || exit 1
for f in edges.txt cover.txt; do
  if cmp build/routes/$f tables/$f; then echo "$f: the same, byte for byte"; else echo "$f: DIFFERENT"; exit 1; fi
done

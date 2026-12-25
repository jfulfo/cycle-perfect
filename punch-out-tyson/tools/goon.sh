#!/bin/sh
# goes on with the whole-fight search, keeping the finished lists: setsid nohup sh tools/goon.sh OUT T MARGIN ALLBASE [build] >> OUT.log
[ "$5" = build ] && { for t in edges count3 clos2; do nice g++ -O3 -march=native -w -DFASTRX -I build -pthread -o build/${t%[23]}4 tools/$t.cpp || exit 1; done; }
exec python3 tools/fight3.py $1 $2 $3 4 $4

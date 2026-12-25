#!/bin/sh
# build, then the whole-fight search, detached: setsid nohup sh tools/go.sh OUT T MARGIN ALLBASE > OUT.log   (ALLBASE: finished result of tools/closall.sh)
for t in edges count3 clos2; do nice g++ -O3 -march=native -w -DFASTRX -I build -pthread -o build/${t%[23]}4 tools/$t.cpp || exit 1; done
rm -f $1.kd $1.kdnew $1.kn $1.rs $1.res $1.p $1.p.* $1.a $1.a.* $1.x $1.x.* $1.start $1.want $1.elog $1.clog $1.line $1.m $1.mx $1.mw $1.mo
echo "commit $(git rev-parse --short HEAD 2>/dev/null || echo none), changed files: $(git status --short src tools 2>/dev/null | wc -l), ALLBASE $4, HASHSEED ${HASHSEED:-none}"
exec python3 tools/fight3.py $1 $2 $3 4 $4

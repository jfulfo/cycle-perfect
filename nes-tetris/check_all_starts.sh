#!/bin/sh
# The theorem about all starts (StatementAll.lean). Run check.sh first: this needs the parts and data that it leaves. 82 more parts; about four hours in the source project with 4 threads.
# JOBS=n builds n parts at a time. Can be started again: Lake keeps finished parts. The files in starts/ are hints and buttons; wrong ones make a part fail.
cd "$(dirname "$0")" || exit 1
[ -f Closed/Tetris/MainAll.lean ] && [ -f local/Tetris/walks.bin ] || { echo "run check.sh first"; exit 1; }
set -- Closed/Tetris/StD.lean Closed/Tetris/StC*.lean Closed/Tetris/StB*.lean Closed/Tetris/StA*.lean Closed/Tetris/Any*.lean
while [ $# -gt 0 ]; do                       # JOBS parts at a time, 1 if not set; none is left out
  g=; n=0; while [ $# -gt 0 ] && [ $n -lt "${JOBS:-1}" ]; do g="$g Closed.Tetris.$(basename "$1" .lean)"; shift; n=$((n + 1)); done
  s=$(date +%s)
  lake build $g > .tmp/build.log 2>&1 || { tail -n 8 .tmp/build.log; echo "$g FAILED: no theorem"; exit 1; }
  echo "$g accepted, $(($(date +%s) - s)) s"
done
lake build StatementAll || exit 1
lake env lean checks/ReportAll.lean > .tmp/ReportAll.txt || { cat .tmp/ReportAll.txt; exit 1; }
# compared without regard to line breaks
for f in checks/ReportAll.expected .tmp/ReportAll.txt; do tr -s ' \n' ' ' < $f; echo; done | uniq | wc -l | grep -qx ' *1'
if [ $? = 0 ]; then echo "OK: ReportAll is as published"
else echo "DIFFERENT from checks/ReportAll.expected"; exit 1; fi

#!/bin/sh
# After a finished tools/repeat.sh local/NAME 2382 14: writes local/format/, the data that the independent check (folder check/) reads; described in rules/FORMAT.md.
# usage: sh tools/export.sh local/NAME        a few minutes, 1.5 GB of disk. The last stage of the search runs again over the finished lists, on copies.
export PATH=/usr/local/bin:/usr/bin:/bin; o=$1; f=local/format; [ -f $o.p ] && [ -f ${o}all.tab ] || { echo "no finished search $o"; exit 1; }
[ -e $f ] && { echo "$f exists already"; exit 1; }; mkdir -p $f
for x in $o.*; do case $x in *.log|*.out) ;; *) cp $x $f/fight.${x#$o.};; esac; done
OUTF=$f python3 tools/fight3.py $f/fight 2382 14 4 ${o}all > $f/export.log 2>&1 || { tail -3 $f/export.log; exit 1; }
for x in tab hit rs smp; do cp ${o}all.$x $f/set.$x; done
grep WRITTEN $f/export.log; tail -1 $f/export.log

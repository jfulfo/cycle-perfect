#!/bin/bash
# game.sh QNAME RNAME OUT STARTFRAME : one complete game in MAME from the lists QNAME.txt and RNAME.txt with their lever schedules .lag, then the comparisons with the lists and the score
here=$(cd "$(dirname "$0")" && pwd)
QIN=$1.txt QLGS="$(cat $1.lag)" IN=$2.txt LGS="$(cat $2.lag)" CFG=1 TO=175 L=replay.lua X=14000 K=600 LA=1 LB=8 OUT=$3 bash "$here/run.sh" poleposa2 ${SEC:-246} > $3.log
grep "ERR\|done\|wanted" $3.log | head; grep "3/[3589]\|3/1[0-2]\|4/[01] " $3.log | cut -c1-190
echo "qualifying: $(python3 -I "$here/../div.py" $3.ram $1.txt 122 | tail -1)"; python3 -I "$here/../div.py" $3.ram $2.txt $(($4+1)) | cut -c1-240 | tail -6
python3 -I "$here/../scorelog.py" $3.add

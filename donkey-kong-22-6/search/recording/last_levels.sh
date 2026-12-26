#!/bin/sh
# last_levels.sh CLIMBDIR SEED THREADS : from screen 116 of CLIMBDIR (first frame of 22-1) search 22-1..22-5 with another random choice, then try
# seven rivets from every arrival at 22-6 that it found. Results in work/arr_SEED
d=work/arr_$2; mkdir -p $d/won; cp $1/116.in $d/; [ -f $1/116.poke ] && cp $1/116.poke $d/
SD=$2 bin/climb $d $3 600 121 > $d/out.txt 2>&1
bin/arrive7 $3 512 $d/won $(ls $d/arrival_*.in | sed 's/\.in$//') > $d/arrive7.log 2>&1

#!/bin/bash
# Many short tries from states saved at level 240. One thread.   usage: ROM=your_dump TABLE=crash-table console/top.sh OUT SAVED_DIR MTOP SEED_FROM SEED_TO
cd "$(dirname "$0")/.."; for s in $(seq $4 $5); do D=$1/top; rm -rf $D; mkdir -p $D; cp $2/ck.bin $2/in.bin $D/
  SALT=$s BRQ=1 MIN0=14 MTOP=$3 THR=20 MAXTRY=${MAXTRY:-60} nice -n 10 timeout 300 stdbuf -oL build/short ${ROM:?} ${TABLE:?} $D > $D/log.txt 2>&1
  w=$(grep -c '^wrap' $D/log.txt); echo "$(basename $2) $3 $s $w | $(grep '^margins' $D/log.txt) | $(grep STOP $D/log.txt | sed 's/.*found: //')" >> $1/top.txt
  [ $w -gt 0 ] && mkdir -p $1/good && cp $D/in.bin $1/good/$(basename $2)_t$3_s$s.bin; done; true

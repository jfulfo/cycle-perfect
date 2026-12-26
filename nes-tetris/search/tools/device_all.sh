#!/bin/bash
# All cases of tools/device.cpp one after the other. usage: tools/device_all.sh ROM MOVIE PICTURES RUNS OUT
cd "$(dirname "$0")/.."; echo "== control: must stop" >> $5; OLD_DEVICE=1 tools/device.sh $1 $2 $3 1 23 >> $5; tools/device.sh $1 $2 $3 200 11 >> $5; for k in "FF 0" "mostly 0" "s4 0" "s8 0" "s128 0" "random 1" "random -1" "random 2" "random -2"; do tools/device.sh $1 $2 $3 $4 23 $k | cat >> $5; done

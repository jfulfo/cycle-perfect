#!/bin/bash
# write.sh FOLDER MOVIE SEED SECONDS: MAME state at the end of MOVIE (a ready state of shape), then the search for the shots and turns that write the loader, without memory writes
D=$1; mkdir -p $D/sta/tempest1; M=$(cd "$(dirname "$2")" && { pwd -W 2>/dev/null || pwd; })/$(basename "$2"); unset SP; export STATE=rdy MOVIE=$M RUNDIR=$PWD/$D
timeout 200 ./mame.sh mkstate.lua -nothrottle > $D/mk.log 2>&1 </dev/null
SEED=$3 TRIES=20000 T=$4 LIM=6000 DBG=1 HASH=1 timeout $4 nice -n 15 ./mame.sh writer_play.lua -nothrottle > $D/w.log 2>&1 </dev/null

#!/bin/sh
# meet_waits.sh DIR THREADS SEED MINUTES : the closing search for the lap in DIR; it leaves the movie PRE x 32 frames before the free stretch, so that the counter 6019 has time to spread over all its values
export PH=1175 XW=2 NM=1 HV=304 PRE=${PRE:-60} POOL=${POOL:-20000} CAP=${CAP:-3000}
bin/r_close close $1/L4.in $((1082291-30-32*PRE)) $1/X.in $1/closed$3 $2 $3 $4

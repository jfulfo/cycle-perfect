#!/bin/bash
# climbs.sh N LEVELS...: N climbers
n=$1; shift; for i in $(seq 1 $n); do ./climb2.sh $i $@ & done; wait

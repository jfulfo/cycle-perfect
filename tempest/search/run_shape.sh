#!/bin/bash
# run_shape.sh SECONDS seeds... : one search for each seed at the same time, from w32start.txt (the recorded game up to level 32)
t=$1; shift; for s in "$@"; do nice -n 15 ./shape w32start.txt $s $t o$s.txt > o$s.log 2>&1 & done; wait; tail -qn 2 $(for s in "$@"; do echo o$s.log; done)

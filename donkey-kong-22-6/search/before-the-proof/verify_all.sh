#!/bin/bash
# Builds everything and runs every check of the search before the proof. Output in work/. Run it in this folder; DKROM = folder with the four program files.
# About 15 to 25 minutes on 3 threads.
set -e; set -o pipefail; mkdir -p work; L=work; export OMP_NUM_THREADS=${OMP_NUM_THREADS:-3}
sh build.sh
echo "1 selftest";  ./bin/boot selftest | tee $L/1_selftest.txt
echo "2 timer";     ./bin/look 22 5 | grep -a "frame" | tee $L/2_timer.txt | tail -1
echo "4 full-game lockstep"; ./bin/difftest2 6000 11 | tee $L/4_difftest2.txt
echo "5 enemy-free lockstep"; ./bin/difftest 4000 5 | tee $L/5_difftest.txt
echo "6 model search, no timer"; ./bin/bfs 28 1 > $L/6_bfs_no_timer.txt; grep -a "ALL EIGHT\|search ended" $L/6_bfs_no_timer.txt
echo "7 model search, exact timer"; ./bin/bfs 27 1 4000 1106 > $L/7_bfs_timer.txt; grep -a "7 rivets\|ALL EIGHT\|search ended" $L/7_bfs_timer.txt
echo "8 same search, each step executed by the ROM"; ./bin/rombfs 27 1106 3 > $L/8_rombfs.txt; tail -1 $L/8_rombfs.txt
echo "9 dependency audit"; ./bin/audit 900 > $L/9_audit.txt; wc -l $L/9_audit.txt
if [ -d "$SST" ]; then echo "10 SingleStepTests"; bash run_sst.sh 2>&1 | grep -a '^tests' > $L/10_sst.txt || true; awk '{t+=$2;b+=$4} END{print "files",NR,"tests",t,"bad",b}' $L/10_sst.txt; fi
echo "11 model search without hazard squares, exact timer"; ./bin/bfs 28 0 4000 1106 > $L/bfs_timer_no_squares.log; grep -a "7 rivets\|ALL EIGHT\|search ended" $L/bfs_timer_no_squares.log
echo "12 same search, each step executed by the ROM"; ./bin/rombfs 27 1106 3 1 0 > $L/rombfs_no_squares.log; tail -1 $L/rombfs_no_squares.log
echo "13 every state with a hammer, each step executed by the ROM"; ./bin/hammer > $L/hammer.txt; grep -a "mismatches\|closest" $L/hammer.txt
echo ALL-STEPS-FINISHED

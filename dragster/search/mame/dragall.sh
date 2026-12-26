#!/bin/sh
# The best race (best0.rle: pairs "count state"; 1 = gas button, 2 = stick to the left; one state is held for two frames) in MAME 0.289 (a2600),
# with both phases of the first frame, then five controls with one changed gas button.
# usage: MAME=/path/to/mame sh dragall.sh ROM OUTDIR     everything is written to OUTDIR
cd "$(dirname "$0")"; ROM=$1; O=$2; mkdir -p "$O"; cp drag.lua best0.rle "$O"; cd "$O"; export XD="$(pwd -W 2>/dev/null || pwd)"
go(){ export OUT=$1; "${MAME:-mame}" a2600 -cart "$ROM" -video none -sound none -nothrottle -skip_gameinfo -seconds_to_run 60 -autoboot_script drag.lua -autoboot_delay 0 -cfg_directory c$OUT -nvram_directory n$OUT -homepath . -snapshot_directory . > $OUT.log 2>&1; echo "rc $?"; grep -v "Average speed" $OUT.log | head; cat $OUT.txt; }
WAIT=43 PH=1 SNAP=1 go dragster
WAIT=43 PH=0 go dragster_b | tail -1
for f in 78 95 120 200 244; do printf "control step $f: "; WAIT=43 PH=1 FLIP=$f go dctl_$f | grep "FINI\|NO F"; done

#!/bin/sh
# The two runs in MAME 0.289 (a2600), then five controls with one changed input, which must fail or give another time.
# usage: MAME=/path/to/mame sh barall.sh ROM OUTDIR [another run.input]     everything is written to OUTDIR
cd "$(dirname "$0")"; ROM=$1; O=$2; mkdir -p "$O"; cp bar.lua ../../runs/igt912.input ../../runs/short913.input "$O"; [ -n "$3" ] && cp "$3" "$O"; cd "$O"; export XD="$(pwd -W 2>/dev/null || pwd)"
go(){ export OUT=$1; "${MAME:-mame}" a2600 -cart "$ROM" -video none -sound none -nothrottle -skip_gameinfo -seconds_to_run 60 -autoboot_script bar.lua -autoboot_delay 0 -cfg_directory c$OUT -nvram_directory n$OUT -homepath . -snapshot_directory . > $OUT.log 2>&1; echo "rc $?"; grep -v "Average speed" $OUT.log | head; cat $OUT.txt; }
for f in *.input; do m=${f%.input}; MV=$f OFF=40 SNAP=1 go $m | grep "FINI\|DID\|later\|rror"; done
for f in 7:U 100:U 128:D 400:D 829:D 166:U; do printf "control $f: "; MV=short913.input OFF=40 FLIP=$f go ctl_$(echo $f|tr : _) | grep "FINI\|DID"; done

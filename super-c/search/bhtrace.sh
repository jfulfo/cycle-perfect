#!/bin/bash
# bhtrace.sh INP OUT FROM TO [pc-only-list]: every instruction (cycle, address) in BizHawk for frames FROM..TO
# BIZHAWK = folder of BizHawk 2.11.1, ROM = the game file; run it in Git Bash
cd "$(dirname "$0")"; W=$(cygpath -m "$PWD" 2>/dev/null || pwd)
sed "s#@DIR@#$W#;s#h1_far.inp#$1#;s#cy2.txt#$2#;s#<406#<$4#;s#>=402#>=$3#" trace.lua.tpl > bt_$$.lua
timeout ${T:-300} "$BIZHAWK/EmuHawk.exe" "--config=$BIZHAWK/config.ini" "--lua=$W/bt_$$.lua" "${ROM:-$W/superc.nes}" > bt_$$.log 2>&1; rm -f bt_$$.lua bt_$$.log; wc -l $2

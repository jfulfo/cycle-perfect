#!/bin/bash
# bh.sh INP OUT OFF SHOT-EVERY SHOT-FROM TAIL : plays an input file (2 bytes a frame) from power-on in BizHawk
# BIZHAWK = folder of BizHawk 2.11.1, ROM = the game file; run it in Git Bash
cd "$(dirname "$0")"; W=$(cygpath -m "$PWD" 2>/dev/null || pwd); mkdir -p shots
sed "s#@DIR@#$W#;s#@INP@#$1#;s#@OUT@#$2#g;s#@OFF@#$3#;s#@SHOT@#${4:-0}#;s#@FROM@#${5:-0}#;s#@TAIL@#${6:-0}#" bh.lua.tpl > bh_$$.lua
ROM=${ROM:-$W/cv3.nes}
timeout ${T:-110} "$BIZHAWK/EmuHawk.exe" "--config=$BIZHAWK/config.ini" "--lua=$W/bh_$$.lua" "$ROM" > $2.log 2>&1; echo "exit $?"; rm -f bh_$$.lua; ls -la $2.ram

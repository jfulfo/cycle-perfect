#!/bin/bash
# bh.sh file.ev out OFF [tail] : plays an .ev file (with its BY HAND pokes) from power-on in BizHawk, RAM after every frame -> out
# BIZHAWK = folder of BizHawk 2.11.1, ROM = the game file; run it in Git Bash
cd "$(dirname "$0")"; W=$(cygpath -m "$PWD" 2>/dev/null || pwd)
sed "s#@DIR@#$W#;s#@INP@#$1#;s#@OUT@#$2#g;s#@OFF@#$3#;s#@TAIL@#${4:-0}#" bh.lua.tpl > bh_$$.lua
timeout ${T:-110} "$BIZHAWK/EmuHawk.exe" "--config=$BIZHAWK/config.ini" "--lua=$W/bh_$$.lua" "${ROM:-$W/contra.nes}" > $2.log 2>&1; echo "exit $?"; rm -f bh_$$.lua; ls -la $2

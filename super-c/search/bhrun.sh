#!/bin/bash
# bhrun.sh INP OUT OFF A B : plays an input file from power-on in BizHawk and writes the RAM after each frame A..B
# BIZHAWK = folder of BizHawk 2.11.1, ROM = the game file; run it in Git Bash
cd "$(dirname "$0")"; W=$(cygpath -m "$PWD" 2>/dev/null || pwd)
sed "s#@DIR@#$W#;s#@INP@#$1#;s#@OUT@#$2#;s#@OFF@#$3#;s#@A@#$4#;s#@B@#$5#;s#@EXTRA@#${6:-}#" bhrun.lua.tpl > bhrun_$$.lua
ROM=${ROM:-$W/superc.nes}
timeout ${T:-300} "$BIZHAWK/EmuHawk.exe" "--config=$BIZHAWK/config.ini" "--lua=$W/bhrun_$$.lua" "$ROM" > $2.log 2>&1; echo "exit $?"; rm -f bhrun_$$.lua; ls -la $2

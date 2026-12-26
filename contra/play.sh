#!/bin/sh
# Plays a recording in BizHawk 2.11.1 with your own copy of Contra (USA).
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/contra.nes sh play.sh watch NEWFOLDER [FROM]                       from power-on at normal speed, or fast up to frame FROM
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/contra.nes sh play.sh check NEWFOLDER [control-shot|control-byte]  as fast as it can; prints OK or FAILED, saves pictures
# The two controls lack one press each and must end with FAILED.
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; file=ending; from=1
case $mode in check|watch) ;; *) sed -n 2,5p "$0"; exit 1 ;; esac
case $mode:$3 in *:) ;; check:control-shot|check:control-byte) file=$3 ;; check:*) echo "control-shot, control-byte or nothing"; exit 1 ;; watch:*) from=$3 ;; esac
[ -n "$BIZHAWK" ] && [ -n "$ROM" ] || { echo "set BIZHAWK and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
[ "$(tail -c +17 "$ROM" | sha1sum | cut -c1-40)" = 979494e7869ac7ab4815fdbd1dc99f893f713fbf ] || { echo "this is not Contra (USA)"; exit 1; }
mkdir -p "$new" && cp "$here/play.lua" "$here/recordings/$file.bk2" "$new/" && cp "$ROM" "$new/contra.nes" && cd "$new" || exit 1
p=$(pwd -W 2>/dev/null || pwd)
CO_OUT="$p" CO_MODE=$mode CO_FROM="$from" CO_SHOTS="${SHOTS:-3486 3800 5000 9000}"; export CO_OUT CO_MODE CO_FROM CO_SHOTS
"$BIZHAWK" "--movie=$p/$file.bk2" "--lua=$p/play.lua" "$p/contra.nes" > bizhawk.txt 2>&1
if [ $mode = check ]; then tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK; fi

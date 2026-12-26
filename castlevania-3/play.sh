#!/bin/sh
# Plays the recording in BizHawk 2.11.1 with your own copy of Castlevania III: Dracula's Curse (USA).
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania3.nes sh play.sh watch NEWFOLDER [FROM]       from power-on at normal speed, or fast up to frame FROM
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania3.nes sh play.sh check NEWFOLDER [control]    as fast as it can; prints OK or FAILED, saves pictures
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; file=ending; from=1
case $mode in check|watch) ;; *) sed -n 2,4p "$0"; exit 1 ;; esac
case $mode:$3 in check:|watch:) ;; check:control) file=control ;; check:*) echo "control or nothing"; exit 1 ;; watch:*) from=$3 ;; esac
[ -n "$BIZHAWK" ] && [ -n "$ROM" ] || { echo "set BIZHAWK and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new" && cp "$here/play.lua" "$here/recordings/$file.bk2" "$new/" || exit 1
# the recording expects a fixed 16-byte header, whatever your file has: 16 x 16 KB, 16 x 8 KB, board 5
{ printf 'NES\032\020\020\120\010\000\000\000\000\000\000\000\001'; tail -c +17 "$ROM"; } > "$new/castlevania3.nes"
cd "$new" && echo "0bb28dd9c2f8dfabb3349d1f65407b941ee78435  castlevania3.nes" | sha1sum -c --quiet || { echo "this is not Castlevania III (USA)"; exit 1; }
p=$(pwd -W 2>/dev/null || pwd)
CV_OUT="$p" CV_MODE=$mode CV_FROM="$from" CV_SHOTS="${SHOTS:-24500 26300 30113 37813}"; export CV_OUT CV_MODE CV_FROM CV_SHOTS
"$BIZHAWK" "--movie=$p/$file.bk2" "--lua=$p/play.lua" "$p/castlevania3.nes" > bizhawk.txt 2>&1
if [ $mode = check ]; then tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK; fi

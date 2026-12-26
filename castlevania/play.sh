#!/bin/sh
# Plays the recording in BizHawk 2.11.1 with your own copy of Castlevania (USA), first revision.
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania.nes sh play.sh watch NEWFOLDER [FROM]       from power-on at normal speed, or fast up to frame FROM
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/castlevania.nes sh play.sh check NEWFOLDER [control]    as fast as it can; prints OK or FAILED, saves pictures
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; file=ending; from=1
case $mode in check|watch) ;; *) sed -n 2,4p "$0"; exit 1 ;; esac
case $mode:$3 in check:|watch:) ;; check:control) file=control ;; check:*) echo "control or nothing"; exit 1 ;; watch:*) from=$3 ;; esac
[ -n "$BIZHAWK" ] && [ -n "$ROM" ] || { echo "set BIZHAWK and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new" && cp "$here/play.lua" "$here/recordings/$file.bk2" "$new/" || exit 1
# the recording expects a plain 16-byte header, whatever your file has: 8 x 16 KB, board UNROM
{ printf 'NES\032\010\000\041\000\000\000\000\000\000\000\000\000'; tail -c +17 "$ROM"; } > "$new/castlevania.nes"
cd "$new" && echo "a31b8bd5b370a9103343c866f3c2b2998e889341  castlevania.nes" | sha1sum -c --quiet || { echo "this is not Castlevania (USA), first revision"; exit 1; }
p=$(pwd -W 2>/dev/null || pwd)
CV_OUT="$p" CV_MODE=$mode CV_FROM="$from" CV_SHOTS="${SHOTS:-9376 9379 9700 13300}"; export CV_OUT CV_MODE CV_FROM CV_SHOTS
"$BIZHAWK" "--movie=$p/$file.bk2" "--lua=$p/play.lua" "$p/castlevania.nes" > bizhawk.txt 2>&1
if [ $mode = check ]; then tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK; fi

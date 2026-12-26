#!/bin/sh
# Plays ending-both.bk2 in Mesen 2.1.1 with your own copy of Castlevania III: Dracula's Curse (USA), from power-on, as fast as it can and without a window.
#   MESEN=/path/to/Mesen.exe ROM=/path/to/castlevania3.nes sh mesen.sh check NEWFOLDER [control] [PHASE]    prints OK or FAILED, saves pictures
# The other recording, ending.bk2, does not reach the ending in Mesen.
# PHASE is where the picture chip and the processor's clock stand at power-on: 26/7 if you give none, or 24/7 25/7 27/7 24/8 25/8 26/8
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; file=ending-both; phase=26/7
[ "$mode" = check ] || { sed -n 2,5p "$0"; exit 1; }
[ "$3" = control ] && { file=control-both; phase=${4:-26/7}; } || phase=${3:-26/7}
case $phase in 24/7|25/7|26/7|27/7|24/8|25/8|26/8) ;; *) sed -n 2,5p "$0"; exit 1 ;; esac
[ -n "$MESEN" ] && [ -n "$ROM" ] || { echo "set MESEN and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
mkdir -p "$new" && cp "$here/mesen.lua" "$new/" && unzip -p "$here/recordings/$file.bk2" "Input Log.txt" > "$new/buttons.txt" || exit 1
# the recording expects a fixed 16-byte header, whatever your file has: 16 x 16 KB, 16 x 8 KB, board 5
{ printf 'NES\032\020\020\120\010\000\000\000\000\000\000\000\001'; tail -c +17 "$ROM"; } > "$new/castlevania3.nes"
cd "$new" && echo "0bb28dd9c2f8dfabb3349d1f65407b941ee78435  castlevania3.nes" | sha1sum -c --quiet || { echo "this is not Castlevania III (USA)"; exit 1; }
p=$(pwd -W 2>/dev/null || pwd)
CV_OUT="$p" CV_PHASE="$phase" CV_SHOTS="${SHOTS:-20820 26344 26496 34971 35496}"; export CV_OUT CV_PHASE CV_SHOTS
"$MESEN" --testrunner --timeout=3600 --doNotSaveSettings --debug.scriptWindow.allowIoOsAccess=true \
  --nes.region=Ntsc --nes.ramPowerOnState=AllZeros --nes.randomizeCpuPpuAlignment=false \
  --nes.autoConfigureInput=false --nes.port1.type=NesController --nes.port2.type=NesController \
  "$p/mesen.lua" "$p/castlevania3.nes" > mesen.txt 2>&1 < /dev/null
[ -f result.txt ] || { echo "Mesen did not run the script"; exit 1; }
tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK

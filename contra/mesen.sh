#!/bin/sh
# Plays ending.bk2 in Mesen 2.1.1 with your own copy of Contra (USA), from power-on, as fast as it can and without a window.
#   MESEN=/path/to/Mesen.exe ROM=/path/to/contra.nes sh mesen.sh check NEWFOLDER [control-shot|control-byte] [PHASE]    prints OK or FAILED, saves pictures
# PHASE is where the picture chip and the processor's clock stand at power-on: 26/7 if you give none, or 24/7 25/7 27/7 24/8 25/8 26/8
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; file=ending; phase=${3:-26/7}
[ "$mode" = check ] || { sed -n 2,4p "$0"; exit 1; }
case $3 in control-shot|control-byte) file=$3; phase=${4:-26/7} ;; esac
case $phase in 24/7|25/7|26/7|27/7|24/8|25/8|26/8) ;; *) sed -n 2,4p "$0"; exit 1 ;; esac
[ -n "$MESEN" ] && [ -n "$ROM" ] || { echo "set MESEN and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
[ "$(tail -c +17 "$ROM" | sha1sum | cut -c1-40)" = 979494e7869ac7ab4815fdbd1dc99f893f713fbf ] || { echo "this is not Contra (USA)"; exit 1; }
mkdir -p "$new" && cp "$here/mesen.lua" "$new/" && unzip -p "$here/recordings/$file.bk2" "Input Log.txt" > "$new/buttons.txt" && cp "$ROM" "$new/contra.nes" && cd "$new" || exit 1
p=$(pwd -W 2>/dev/null || pwd)
CO_OUT="$p" CO_PHASE="$phase" CO_SHOTS="${SHOTS:-3486 3800 5000 9000}"; export CO_OUT CO_PHASE CO_SHOTS
"$MESEN" --testrunner --timeout=3600 --doNotSaveSettings --debug.scriptWindow.allowIoOsAccess=true \
  --nes.region=Ntsc --nes.ramPowerOnState=AllZeros --nes.randomizeCpuPpuAlignment=false \
  --nes.autoConfigureInput=false --nes.port1.type=NesController --nes.port2.type=NesController \
  "$p/mesen.lua" "$p/contra.nes" > mesen.txt 2>&1 < /dev/null
[ -f result.txt ] || { echo "Mesen did not run the script"; exit 1; }
tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK

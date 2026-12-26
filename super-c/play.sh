#!/bin/sh
# Plays a recording in BizHawk 2.11.1 with your own copy of Super C (USA).
#   BIZHAWK=/path/to/EmuHawk.exe ROM=/path/to/super-c.nes sh play.sh watch NEWFOLDER [credits|text] [FROM]    from power-on at normal speed, or fast up to frame FROM
#   BIZHAWK=... ROM=... sh play.sh check NEWFOLDER [credits|text|credits-control|text-control]                as fast as it can; prints OK or FAILED, saves pictures
here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$2; n=${3:-credits}
case $mode in check|watch) ;; *) sed -n 2,4p "$0"; exit 1 ;; esac
case $n in
  credits|credits-control) shots="4790 4794 5100 7700" ;;
  text|text-control) shots="4790 5070 5420 5920 9000" ;;
  *) echo "credits, text, credits-control or text-control"; exit 1 ;;
esac
[ -n "$BIZHAWK" ] && [ -n "$ROM" ] || { echo "set BIZHAWK and ROM"; exit 1; }
[ -n "$new" ] && [ ! -e "$new" ] || { echo "give the name of a folder that does not exist yet"; exit 1; }
(cd "$here" && sha256sum -c --quiet SHA256SUMS) || exit 1
[ "$(tail -c +17 "$ROM" | sha1sum | cut -c1-40)" = b630af147818fa61a1b45551f35c4fb4bc1357aa ] || { echo "this is not Super C (USA)"; exit 1; }
mkdir -p "$new" && cp "$here/play.lua" "$here/recordings/$n.bk2" "$new/" && cp "$ROM" "$new/super-c.nes" && cd "$new" || exit 1
p=$(pwd -W 2>/dev/null || pwd)
SC_OUT="$p" SC_MODE=$mode SC_NAME=$n SC_FROM="${4:-1}" SC_SHOTS="${SHOTS:-$shots}"; export SC_OUT SC_MODE SC_NAME SC_FROM SC_SHOTS
"$BIZHAWK" "--movie=$p/$n.bk2" "--lua=$p/play.lua" "$p/super-c.nes" > bizhawk.txt 2>&1
if [ $mode = check ]; then tr -d '\r' < result.txt; tr -d '\r' < result.txt | grep -qx OK; fi

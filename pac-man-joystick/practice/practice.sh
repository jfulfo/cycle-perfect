#!/bin/sh
# The same as practice.bat, for a shell:  MAME=/path/to/mame ROMS=/folder/with/pacman.zip sh practice.sh 1|2|3|4|5
# 1 watch the machine   2 the exact push, quick   3 the exact push after the whole level   4 the last 10 seconds   5 the whole level
# HELP=0: no countdown before the exact push. TRIES=n: stop after n tries. EXTRA: more options for MAME.
cd "$(dirname "$0")" || exit 1
[ -n "$MAME" ] && [ -f "$ROMS/pacman.zip" ] || { sed -n 2,4p "$0"; exit 1; }
all() { echo "${1}794,${1}808,${1}813,${1}815,${1}816"; }
FIRST=0
case $1 in
  1) MODE=watch; START=level808 ;;
  2) MODE=exact; START=$(all exact); FIRST=2641 ;;
  3) MODE=exact; START=$(all level) ;;
  4) MODE=all; START=$(all end); FIRST=2333 ;;
  5) MODE=all; START=$(all level) ;;
  *) sed -n 2,4p "$0"; exit 1 ;;
esac
export MODE START FIRST COIN
mkdir -p made
for COIN in 794 808 813 815 816; do
  [ -f made/ready$COIN.txt ] && continue
  echo "Making starting point $COIN. This happens only once and takes some seconds."
  "$MAME" pacman -noreadconfig -rompath "$ROMS" -state_directory made/sta -cfg_directory made/make -nvram_directory made/make -homepath made -snapshot_directory made \
    -video none -sound none -nothrottle -skip_gameinfo -autoboot_script make_starts.lua -autoboot_delay 0
  [ -f made/ready$COIN.txt ] || { echo "The starting point $COIN could not be made."; exit 1; }
done
exec "$MAME" pacman -rompath "$ROMS" -state "${START%%,*}" -state_directory made/sta -cfg_directory made/cfg -nvram_directory made -homepath made -snapshot_directory made \
  -window -skip_gameinfo -autoboot_script practice.lua -autoboot_delay 0 $EXTRA

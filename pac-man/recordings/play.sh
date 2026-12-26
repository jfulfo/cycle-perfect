#!/bin/sh
# Plays a recording in stock MAME 0.289, in a new folder. Which recording:
#   full  a whole game, 3,350,500 points, 4 h 47 min (a few minutes without a window); four wrong additions, on levels 8, 12, 13 and 15
#   one   a whole game, 3,340,670 points, 4 h 47 min; one wrong addition, on level 15
#   gain  19,970 -> 29,970 on level 5, 10 min 39 s
#   loss  19,970 -> 10,170 on level 5, 9 min 57 s
# One coin, no coins during play. The plain inputs go through the input ports, by scores.lua. Only watch and report; for onecoin there is a recording by MAME too, for fast:
#   best     a whole game, 3,379,260 points, coin 12 s after power-on, 4 h 50 min; nine wrong additions, on levels 9, 12 and 13 once each and on levels 14, 16 and 18 twice each
#   best8, best7, best6, best5, best4, best3, best2, best1, best0   its controls, 1, 6, 7, 12, 17, 18, 23, 28 and 33 joystick inputs changed: 3,369,460, 3,359,660, 3,349,860, 3,340,060, 3,330,260, 3,320,460, 3,310,660, 3,300,860 and 3,291,060 points
#   seven    an earlier game, 3,368,860 points, coin 12 s after power-on, 4 h 50 min; seven wrong additions, on levels 9, 12, 13, 16 and 18, twice on 16 and 18
#   seven6, seven5, seven4, seven3, seven2, seven1, seven0   its controls, 1, 6, 11, 12, 25, 26 and 31 joystick inputs changed: 3,359,060, 3,349,260, 3,339,460, 3,329,660, 3,319,860, 3,310,060 and 3,300,260 points
#   five     an earlier game, 3,355,660 points, coin 12 s after power-on, 4 h 50 min; five wrong additions, on levels 9, 12, 13, 15 and 18
#   five4, five3, five2, five1, five0   its controls: 3,345,860, 3,336,060, 3,326,260, 3,316,460 and 3,306,660 points
#   former   a still earlier game, 3,350,560 points, coin 12 s after power-on, 4 h 49 min; five wrong additions, on levels 9, 12, 15, 16 and 18
#   former4, former3, former2, former1, former0   its controls: 3,340,760, 3,330,960, 3,321,160, 3,311,360 and 3,301,560 points
#   short    the game with 3,335,360 points up to its wrong addition, 109,950 -> 120,000 on level 8, 11 min 54 s
#   onecoin  a whole game, 3,337,960 points, coin 12 s after power-on, 4 h 48 min; one wrong addition, on level 16, after 24 min 45 s
#   control  the same game with the coin 24 frames later, 3,328,160 points, no wrong addition
#   perfect  a perfect game, 3,333,360 points
#   second         another whole game, 3,335,360 points, coin 12 s after power-on; one wrong addition, on level 8
#   secondcontrol  the same game with the coin 18 frames later, 3,325,560 points, no wrong addition
# watch runs through the time before the coin as fast as the PC can. The games on one coin take no keyboard or joystick then, so that no key can disturb them: close the window with its X.
#   MAME=/path/to/mame ROMS=/folder/with/pacman.zip sh play.sh watch  full|one|gain|loss NEWFOLDER   in a window, at normal speed
#   MAME=...           ROMS=...                     sh play.sh fast   full|one|gain|loss NEWFOLDER   no window, no script; leaves a picture of the end in snap/
#   MAME=...           ROMS=...                     sh play.sh report full|one|gain|loss NEWFOLDER   no window; scores.lua lists every change of the score
# Controls: the same inputs from the plain file, through the input ports, with or without the last coins.
#   ... sh play.sh inputs full|one|gain|loss NEWFOLDER ;  ... sh play.sh nocoin full|one|gain|loss NEWFOLDER ;  ... sh play.sh late full|one|gain|loss NEWFOLDER
plain=; here=$(cd "$(dirname "$0")" && pwd); mode=$1; new=$3
case $2 in
  full) rec=pacman-3350500; end=17249; from=41000 ;;
  one) rec=pacman-3340670; end=17241; from=84000 ;;
  gain) rec=pacman-plus-9800; end=639; from=38600 ;;
  loss) rec=pacman-minus-10000; end=597; from=36000 ;;
  short) rec=pacman-one-coin-short; end=716; from=732; plain=1 ;;
  onecoin) rec=pacman-one-coin-3337960; end=17260; from=720; plain=1 ;;
  control) rec=pacman-one-coin-control-3328160; end=17260; from=744; plain=1 ;;
  second) rec=pacman-one-coin-3335360; end=17310; from=732; plain=1 ;;
  secondcontrol) rec=pacman-one-coin-control-3325560; end=17310; from=750; plain=1 ;;
  best) rec=pacman-one-coin-3379260; end=17469; from=700; plain=1 ;;
  best8) rec=pacman-one-coin-control-3369460; end=17469; from=700; plain=1 ;;
  best7) rec=pacman-one-coin-control-3359660; end=17469; from=700; plain=1 ;;
  best6) rec=pacman-one-coin-control-3349860; end=17469; from=700; plain=1 ;;
  best5) rec=pacman-one-coin-control-3340060; end=17469; from=700; plain=1 ;;
  best4) rec=pacman-one-coin-control-3330260; end=17469; from=700; plain=1 ;;
  best3) rec=pacman-one-coin-control-3320460; end=17469; from=700; plain=1 ;;
  best2) rec=pacman-one-coin-control-3310660; end=17469; from=700; plain=1 ;;
  best1) rec=pacman-one-coin-control-3300860; end=17469; from=700; plain=1 ;;
  best0) rec=pacman-one-coin-control-3291060; end=17469; from=700; plain=1 ;;
  seven) rec=pacman-one-coin-3368860; end=17461; from=700; plain=1 ;;
  seven6) rec=pacman-one-coin-control-3359060; end=17461; from=700; plain=1 ;;
  seven5) rec=pacman-one-coin-control-3349260; end=17461; from=700; plain=1 ;;
  seven4) rec=pacman-one-coin-control-3339460; end=17461; from=700; plain=1 ;;
  seven3) rec=pacman-one-coin-control-3329660; end=17461; from=700; plain=1 ;;
  seven2) rec=pacman-one-coin-control-3319860; end=17461; from=700; plain=1 ;;
  seven1) rec=pacman-one-coin-control-3310060; end=17461; from=700; plain=1 ;;
  seven0) rec=pacman-one-coin-control-3300260; end=17461; from=700; plain=1 ;;
  five) rec=pacman-one-coin-3355660; end=17425; from=700; plain=1 ;;
  five4) rec=pacman-one-coin-control-3345860; end=17425; from=700; plain=1 ;;
  five3) rec=pacman-one-coin-control-3336060; end=17425; from=700; plain=1 ;;
  five2) rec=pacman-one-coin-control-3326260; end=17425; from=700; plain=1 ;;
  five1) rec=pacman-one-coin-control-3316460; end=17425; from=700; plain=1 ;;
  five0) rec=pacman-one-coin-control-3306660; end=17425; from=700; plain=1 ;;
  former) rec=pacman-one-coin-3350560; end=17360; from=735; plain=1 ;;
  former4) rec=pacman-one-coin-control-3340760; end=17360; from=735; plain=1 ;;
  former3) rec=pacman-one-coin-control-3330960; end=17360; from=735; plain=1 ;;
  former2) rec=pacman-one-coin-control-3321160; end=17360; from=735; plain=1 ;;
  former1) rec=pacman-one-coin-control-3311360; end=17360; from=735; plain=1 ;;
  former0) rec=pacman-one-coin-control-3301560; end=17360; from=735; plain=1 ;;
  perfect) rec=pacman-one-coin-perfect-3333360; end=17246; from=600; plain=1 ;;
  *) new= ;;
esac
[ -n "$MAME" ] && [ -n "$ROMS" ] && [ -n "$new" ] || { sed -n 2,27p "$0"; exit 1; }
[ ! -e "$new" ] || { echo "$new exists already; use a new folder, so that no old settings are read"; exit 1; }
(cd "$here" && sha256sum -c SHA256SUMS) || exit 1
if [ -n "$plain" ]; then
  if [ $mode = fast ] && [ -f "$here/$rec.inp" ]; then plain=; else case $mode in watch|report) ;; *) echo "only watch and report for $2"; exit 1 ;; esac; fi
  mkdir -p "$new/inp" "$new/cfg" && gzip -dc "$here/$rec.inputs.gz" > "$new/inp/$rec.inputs" && cp "$here/cfg/pacman-cd.cfg" "$new/cfg/pacman.cfg" || exit 1
  [ -n "$plain" ] || cp "$here/$rec.inp" "$new/inp/" || exit 1
else
  mkdir -p "$new/inp" "$new/cfg" && cp "$here/$rec.inp" "$here/$rec.inputs" "$new/inp/" && cp "$here/cfg/pacman.cfg" "$new/cfg/" || exit 1
fi
cp "$here/scores.lua" "$new/" && cd "$new" || exit 1
play="-playback $rec.inp"; quiet="-video none -sound none -nothrottle -seconds_to_run $end"
script="-autoboot_script scores.lua -autoboot_delay 0"; export REPORT=report.txt
set -- pacman -noreadconfig -rompath "$ROMS" -input_directory inp -cfg_directory cfg -nvram_directory nvram -snapshot_directory snap \
  -state_directory sta -homepath . -skip_gameinfo
if [ -n "$plain" ]; then
  export INPUTS="inp/$rec.inputs" VARIANT= FROM=$from
  if [ $mode = watch ]; then export FASTUNTIL=$((from - 300)); exec "$MAME" "$@" -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none $script; fi
  "$MAME" "$@" $quiet $script; mode=done
fi
case $mode in
  done) ;;
  watch) exec "$MAME" "$@" -window $play ;;
  fast) exec "$MAME" "$@" $play $quiet ;;
  report) "$MAME" "$@" $play $quiet $script ;;
  inputs|nocoin|late) INPUTS="inp/$rec.inputs" VARIANT=$mode FROM=$from "$MAME" "$@" $quiet $script ;;
  *) echo "watch, fast, report, inputs, nocoin or late?"; exit 1 ;;
esac
head -n 1 report.txt; tail -n 4 report.txt
# The game shows six digits. Count how often they started again at 0, and list every change that the rules do not explain:
# in one frame there can be a dot (10) or an energizer (50), and a ghost (200 to 1,600) or a fruit (100 to 5,000).
# A frame can end in the middle of an addition. If the score is right one frame later, that is listed as half-finished and not as unexplained.
awk 'BEGIN { split("0 10 50", a, " "); split("0 200 400 800 1600 100 300 500 700 1000 2000 3000 5000", b, " ")
             for (i in a) for (j in b) { ok[a[i] + b[j]] = 1; for (k in a) two[a[i] + a[k] + b[j]] = 1 } }
  function flush() { if (held != "") print "not explained by the rules: " held; held = "" }
  /^frame/ { s = $3 + 0; f = $2 + 0
             if (seen) { d = s - last; if (d < -900000) { d += 1000000; turns++ }
               if (held != "" && f == lastf + 1 && ((hd + d) in two)) { print "half-finished at the end of a frame, right in the next: " held " -> " $0; held = "" }
               else if (!(d in ok)) { if (held != "" && f == lastf + 1) held = held " -> " $0; else { flush(); held = line " -> " $0 }; hd = d }
               else flush() }
             seen = 1; last = s; lastf = f; line = $0 }
  END { flush(); printf "total: %d points (the six digits started again %d times)\n", turns * 1000000 + last, turns }' report.txt

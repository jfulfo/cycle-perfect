#!/bin/sh
# check.sh MOVIE NAME SECONDS: records MOVIE (2 bytes per frame) in MAME through the input ports, plays the .inp back without inputs from the script, compares both, and plays it once more with no script at all (final screen as PNG).
# Needs: MAME=path of mame, ROMS=rompath with the set "pacman", hash.lua and pacman.cfg next to this script. Then, with the emulator of this project: bin/hashcmp MOVIE out/NAME/rec/hash.bin
# No window, no sound. SECONDS: running time for the last step (frames / 60.606 + a few).
cd "$(dirname "$0")" || exit 1; H=$(pwd); O=$H/out/$2; mkdir -p $O/rec $O/play $O/plain; for d in rec play plain; do cp pacman.cfg $O/$d/; done; cp "$1" $O/m.mov
C="pacman -noreadconfig -rompath $ROMS -video none -sound none -nothrottle -skip_gameinfo -input_directory $O"
MOV=$O/m.mov OUT=$O/rec OFF=1 $MAME $C -seconds_to_run 400000 -autoboot_delay 0 -autoboot_script hash.lua -record $2.inp -cfg_directory $O/rec -nvram_directory $O/rec/nv -homepath $O/rec
MOV=$O/m.mov OUT=$O/play NOINPUT=1 $MAME $C -seconds_to_run 400000 -autoboot_delay 0 -autoboot_script hash.lua -playback $2.inp -cfg_directory $O/play -nvram_directory $O/play/nv -homepath $O/play
cmp $O/rec/hash.bin $O/play/hash.bin && echo "record and playback: every frame the same"; python3 total.py $O/play/ev.txt
$MAME $C -seconds_to_run $3 -playback $2.inp -cfg_directory $O/plain -nvram_directory $O/plain/nv -homepath $O/plain -snapshot_directory $O/plain

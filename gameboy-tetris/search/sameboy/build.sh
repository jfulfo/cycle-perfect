#!/bin/sh
# Builds the comparisons with SameBoy v1.0.5 (its core unmodified) into ../build/sb.
#   SB=folder of the SameBoy source sh sameboy/build.sh
# GB: the folder with our core, as in the Makefile.
set -e
cd "$(dirname "$0")"; SB=${SB:?folder of the SameBoy v1.0.5 source}; GB=${GB:-../../tools/routes}; O=../build/sb; mkdir -p $O
D="-DGB_INTERNAL -DGB_DISABLE_REWIND -DGB_DISABLE_DEBUGGER -DGB_DISABLE_CHEATS -DGB_DISABLE_CHEAT_SEARCH -D_GNU_SOURCE -D_USE_MATH_DEFINES"
CF="-std=gnu11 -O3 -ffast-math -DNDEBUG -march=native -w"
if [ ! -f $O/libsb.a ]; then
for f in "$SB"/Core/*.c; do b=$(basename "$f" .c); case $b in rewind|debugger|sm83_disassembler|symbol_hash|cheats|cheat_search) continue;; esac
 echo "$b"; done | xargs -P4 -I{} gcc $CF $D -include ver.h -I"$SB" -c "$SB/Core/{}.c" -o $O/sb_{}.o
ar rcs $O/libsb.a $O/sb_*.o; fi
python3 mkfields.py "$SB/Core/gb.h" "$SB/Core/apu.h" > $O/fields.inc     # names of SameBoy's variables, for messages only
gcc -O2 -march=native -I$GB -c $GB/gb.c -o $O/our_gb.o
for p in xc cmp samecmp; do gcc $CF $D -I"$SB" -I$GB -I$O $p.c $O/our_gb.o $O/libsb.a -lm -o $O/$p; done
for p in bootlen sbany; do gcc $CF $D -I"$SB" $p.c $O/libsb.a -lm -o $O/$p; done

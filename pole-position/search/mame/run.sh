#!/bin/bash
# run.sh SET SECONDS : starts MAME without a window in the current folder with the script L. MAME = the program, ROMS = folder with the ROM sets, CFGDIR = folder with the settings file
here=$(cd "$(dirname "$0")" && pwd); CFGDIR=${CFGDIR:-$here/../../cfg}; L=${L:-record.lua}; w(){ if command -v cygpath >/dev/null; then cygpath -m "$1"; else echo "$1"; fi; }
timeout ${TO:-100} nice -n 10 "$MAME" $1 -rompath "$(w "$ROMS")" -cfg_directory "$(w "$CFGDIR")" -nvram_directory nv_$1 -state_directory st -video none -sound none -autoboot_delay 0 -autoboot_script "$(w "$here/$L")" -nothrottle -seconds_to_run $2 </dev/null 2>&1 | grep "^f[0-9]* st [2345]\|ERR\|^T" | uniq

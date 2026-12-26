#!/bin/bash
# usage: MAME=/path/to/mame ROMS=/folder/with/the/set [RUNDIR=folder] mame.sh SCRIPT.lua [options for MAME]      (other environment variables go to the script)
# On Windows from Git Bash, with paths like C:/... ; no input device is connected, so that nothing can disturb the run
H=$(cd "$(dirname "$0")" && { pwd -W 2>/dev/null || pwd; }); R=${RUNDIR:-$H/run}; mkdir -p "$R"/{cfg,nvram,sta,inp,snap,home}; cd "$R" || exit 1
s=$1; shift
exec "${MAME:?}" tempest1 -rompath "${ROMS:?}" -cfg_directory cfg -nvram_directory nvram -state_directory sta -input_directory inp -snapshot_directory snap -homepath home -window -sound none -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none -skip_gameinfo -autoboot_script "$H/$s" -autoboot_delay 0 "$@"

@echo off
rem run.bat MAME.EXE ROMFOLDER : the same as run.sh for Windows. Use an empty folder: delete "run" before a second try.
rem The game takes no keyboard or joystick, so that no key can disturb it: close the window with its X.
cd /d "%~dp0"
if exist run (echo folder "run" exists already & exit /b 1)
mkdir run\cfg & copy cfg\poleposa2.cfg run\cfg >nul
set O=poleposa2 -rompath "%~2" -cfg_directory run\cfg -nvram_directory run\nv -state_directory run\st -snapshot_directory run -autoboot_delay 0
"%~1" %O% -video none -sound none -nothrottle -seconds_to_run 20 >nul 2>&1
"%~1" %O% -window -keyboardprovider none -mouseprovider none -joystickprovider none -lightgunprovider none -autoboot_script play.lua -seconds_to_run 248

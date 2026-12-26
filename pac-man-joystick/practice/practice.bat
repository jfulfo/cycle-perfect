@echo off
rem Practice for the wrong addition on level 9 of arcade Pac-Man. See READ_ME.txt.

rem Change these two lines: MAME 0.289, and the folder with your own pacman.zip. No game is in this folder.
if not defined MAME set "MAME=C:\mame\mame.exe"
if not defined ROMS set "ROMS=C:\mame\roms"
rem 1: a countdown before the exact push, 0: none
if not defined HELP set HELP=1

cd /d "%~dp0"
if not exist "%MAME%" echo MAME was not found: "%MAME%". Open practice.bat in an editor and change the line with MAME. & goto end
if not exist "%ROMS%\pacman.zip" echo pacman.zip was not found in "%ROMS%". Open practice.bat in an editor and change the line with ROMS. & goto end
if not exist made mkdir made
for %%c in (794 808 813 815 816) do if not exist made\ready%%c.txt call :make %%c
for %%c in (794 808 813 815 816) do if not exist made\ready%%c.txt echo The starting point %%c could not be made. & goto end

set CHOICE=%1
if defined CHOICE goto chosen
echo.
echo 1  watch the machine: it does everything
echo 2  the exact push, quick: starts 3.5 seconds before it. You do only the exact push and the last one. Best for practice
echo 3  the exact push after the whole level: the same, from the start of the level
echo 4  the last 10 seconds: you do everything
echo 5  the whole level: you do everything
set /p CHOICE=Number: 
:chosen
set FIRST=0
if "%CHOICE%"=="1" set MODE=watch& set "START=level808"& goto play
if "%CHOICE%"=="2" set MODE=exact& set FIRST=2641& set "START=exact794,exact808,exact813,exact815,exact816"& goto play
if "%CHOICE%"=="3" set MODE=exact& set "START=level794,level808,level813,level815,level816"& goto play
if "%CHOICE%"=="4" set MODE=all& set FIRST=2333& set "START=end794,end808,end813,end815,end816"& goto play
if "%CHOICE%"=="5" set MODE=all& set "START=level794,level808,level813,level815,level816"& goto play
echo Please choose 1, 2, 3, 4 or 5. & goto end
:play
for /f "delims=," %%s in ("%START%") do set BEGIN=%%s
"%MAME%" pacman -rompath "%ROMS%" -state %BEGIN% -state_directory made\sta -cfg_directory made\cfg -nvram_directory made -homepath made -snapshot_directory made -window -skip_gameinfo -autoboot_script practice.lua -autoboot_delay 0 %EXTRA%
goto end

:make
echo Making starting point %1. This happens only once and takes some seconds.
set COIN=%1
"%MAME%" pacman -noreadconfig -rompath "%ROMS%" -state_directory made\sta -cfg_directory made\make -nvram_directory made\make -homepath made -snapshot_directory made -video none -sound none -nothrottle -skip_gameinfo -autoboot_script make_starts.lua -autoboot_delay 0
exit /b

:end
if "%1"=="" pause

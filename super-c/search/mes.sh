# mes.sh OUT INP PHASE(dot/count) FRAMES : my .inp in Mesen from power-on, memory dump mz/OUT.ram, text mz/OUT.txt
# MESEN = folder of Mesen 2.1.1, ROM = the game file; run it in Git Bash
cd "$(dirname "$0")"; W=$(cygpath -m "$PWD" 2>/dev/null || pwd); mkdir -p mz
python -c "
import sys
b=open(sys.argv[1],'rb').read(); open(sys.argv[2],'wb').write(bytes(int('{:08b}'.format(x)[::-1],2) for x in b))" "$W/$2" "$W/mz/$1.pad"
MRESET=$((0xFACA)) MDMC=${MDMC:-1011} MPAD="$W/mz/$1.pad" MO="$W/mz/$1" MSTART=$3 MSUBC=0 MN=$4 MSHOT=${5:-999999} nice -n 15 timeout 400 "$MESEN/Mesen.exe" --testrunner --timeout=390 --nes.region=Ntsc --nes.ramPowerOnState=AllZeros --nes.randomizeCpuPpuAlignment=false --nes.autoConfigureInput=false --nes.port1.type=NesController --nes.port2.type=NesController "$W/mes.lua" "${ROM:-$W/superc.nes}" > "$W/mz/$1.out" 2>&1 < /dev/null

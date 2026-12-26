#!/bin/bash
# nb.sh tag seed F0 SH list : wide search with the new program (NP=1) from many starts, all brought to frame F0; SH = frames moved by a pause
cd "$(dirname "$0")"; T=$1; S=$2; SH=$4
NP=1 F0=$3 LV=0 LB=${LB:-1} LF=$((3484+SH)) OF=$((3465+SH)) T0=$((3482+SH)) OPENF=$((3459+SH)) TF=$((3483+SH)) KC=400 NZ=4 KP=60 KA=${KA:-300} RF=$((3469+SH)) KEEP=3 PW=3 W1=2.5 HF=4 GS=150 WPB=1 XB=0 X2B=0 nice -n 15 ./${PROG:-beamp23} ${ROM:-contra.nes} ${STARTS:-contra.starts} $S ${P:-6} ${NW:-60000} ${W:-50000} $((3466+SH)) $((${EF:-3496}+SH)) $T @$5 > $T.log 2>&1
echo "$T | $(grep "^frame.*chains" $T.log | awk -v s=$SH '{f=$2+0-s; for(i=1;i<=NF;i++) if($i=="deepest") printf "%d:%d ",f,$(i+1)}' | cut -d' ' -f3-) | $(grep "WILD" $T.log | tr '\n' ' ')"

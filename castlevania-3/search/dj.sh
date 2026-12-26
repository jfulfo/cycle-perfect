# dj.sh SECS TAG MAXFRAMES file@frames.. : ten runs of dj (PROG=dj2: of dj2), then a table of the crashes and rooms
cd "$(dirname "$0")"; ROM=${ROM:-cv3.nes}; mkdir -p o; P=${PROG:-dj}; g++ -O2 -march=native -fpermissive -w -o $P $P.cpp -I../../tools/search/nes || exit 1
unset HOLD; export EXPB=1 NOSEL=1 PEN=${PEN:-40} MAXC=${MAXC:-30000} WHP=${WHP:-8}; T=$2; M=$3; SS=$1; shift 3
for i in 1 2 3 4 5 6 7 8 9 10; do timeout $((SS+40)) nice -n 15 ./$P $ROM $i $SS $M $T $@ > o/log_${T}_$i.txt 2>&1 & done; wait
echo CRASHES; cat o/log_${T}_*.txt | grep "^CRASH" | sort -k3n | cut -c1-190 | head -20; cat o/log_${T}_*.txt | grep "^END" | cut -c1-120; cat o/log_${T}_*.txt | grep "^R " | awk '{k=$3" "$5" "$6; if(!(k in s)||$8<s[k]) s[k]=$8} END{for(k in s) print k,s[k]}' | sort | awk '{split($0,a," "); r=a[1]; if(r!=p){printf "\nroom %s:",r; p=r} printf " %s%s@%s",a[2],a[3]=="CANDLE"?"*":"",a[4]}' | cut -c1-900; echo; cat o/log_${T}_*.txt | grep "^W" | sort -k2nr | head -12

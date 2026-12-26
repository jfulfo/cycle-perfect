# scan.sh PLAN OUTDIR STOP COINS... : 8 at a time
PL=$1; D=$2; S=$3; shift 3; mkdir -p $D; echo $* | tr ' ' '\n' | STOP=$S GIVEUP=6 xargs -P 8 -I{} sh -c 'nice -n 15 taskset -c 0-17 ./fast/mg $PERFECT '$PL' '$D'/g{}.mov {} 1 > '$D'/g{}.txt 2>&1'

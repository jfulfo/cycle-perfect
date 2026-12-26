# ex.sh SECS PROCS TAG "files" [AVOID] [BIAS]
cd "$(dirname "$0")"; ROM=${ROM:-cv3.nes}; mkdir -p ng; [ ex -nt ex.cpp ] || g++ -O2 -march=native -fpermissive -w -o ex ex.cpp -I../../tools/search/nes || exit 1
[ -n "$5" ] && export AVOID=$5; [ -n "$6" ] && export BIAS=$6; EXPB=1 nice -n 15 ./ex $ROM $1 $2 ng/$3 $4

# trk.sh PREFIX REF F0 SECS OUT [FEND]
cd "$(dirname "$0")"; ROM=${ROM:-cv3.nes}; [ trk -nt trk.cpp ] || g++ -O2 -march=native -fpermissive -w -o trk trk.cpp -I../../tools/search/nes || exit 1
EXPB=1 nice -n 15 ./trk $ROM $1 $2 $3 $4 8 $5 $6

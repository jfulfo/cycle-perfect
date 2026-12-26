# trm.sh REF MACHINES SECS OUT
cd "$(dirname "$0")"; ROM=${ROM:-cv3.nes}; [ trm -nt trm.cpp ] || g++ -O2 -march=native -fpermissive -w -o trm trm.cpp -I../../tools/search/nes || exit 1
nice -n 15 ./trm $ROM $1 $2 $3 6 $4

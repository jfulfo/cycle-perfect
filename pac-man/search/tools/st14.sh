# st14 T FROM TO: many ways through level 14 from play T (first hit at the second energizer), cut one frame after the third energizer
D=.tmp/nd/pp/b; mkdir -p $D/starts; s=$2; while [ $s -le $3 ]; do EVF=$D/ev$1.bin nice -n 8 timeout 40 ./bin/multi_nc2 $D/o$1_$s $D/t$1.mov $D/p.txt 14 1 $s > $D/r$1_$s.txt 2>&1; python3 tools/cut14.py $D/o$1_$s $1_$s; s=$((s+1)); done

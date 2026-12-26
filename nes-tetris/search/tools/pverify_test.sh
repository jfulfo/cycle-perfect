#!/bin/bash
# Tries to fool tools/pverify.cpp. usage: tools/pverify_test.sh ROM MOVIE A END [THREADS]     (END may be short of the movie's end: then "NOT CLOSED" is the right answer, and it must be verify's own text)
# Every case must be refused except the first two. The unchanged case comes first, and each damage is checked to have changed the file.
cd "$(dirname "$0")/.."; R=$1 M=$2 A=$3 E=$4 T=${5:-2}; D=.tmp/pvt; rm -rf $D; mkdir -p $D build; F="-O2 -march=native -w -I ${EMU:-../emulator} -I src -pthread"; bad=0
g++ $F -o build/verify_ tools/verify.cpp; g++ $F -o build/states_ tools/states.cpp; g++ $F -o build/pverify tools/pverify.cpp; g++ $F -DTEST_SKIP=3 -o $D/skip tools/pverify.cpp; g++ $F -DTEST_START -o $D/start tools/pverify.cpp
head -c $E $M > $D/m.bin; build/states_ $R $D/m.bin $D/g.bin $E > /dev/null; build/verify_ $R $D/m.bin $A $E > $D/serial.txt
say(){ if [ "$1" = "$2" ]; then echo "ok    $3: $4"; else echo "WRONG $3: $4"; bad=1; fi; }
same(){ $1 $T $2 $R $D/m.bin $A $E > $D/o.txt 2> $D/e.txt; cmp -s $D/o.txt $D/serial.txt; say $? 0 "$3" "same text as verify, $(cat $D/e.txt)"; }
refused(){ $1 $T $2 $R $3 $A $E > $D/o.txt 2> $D/e.txt; r=$?; grep -q "^REFUSED" $D/o.txt; [ $? = 0 ] && [ $r = 2 ]; say $? 0 "$4" "$(tail -n 1 $D/o.txt)"; }
same build/pverify $D/g.bin "unchanged"; same build/pverify $D/none.bin "no guesses at all (one segment)"
python3 - $D $E <<'P'
import sys; D,E=sys.argv[1],int(sys.argv[2]); g=open(D+"/g.bin","rb").read(); m=open(D+"/m.bin","rb").read(); N=E//60000+1; S=len(g)//(((E-1)//60000)+1) if len(g)%(((E-1)//60000)+1)==0 else len(g)//N; assert len(g)%S==0
def w(n,b): assert b!=(m if n[0]=="m" else g); open(D+"/"+n,"wb").write(b)
def flip(b,i,x=1): b=bytearray(b); b[i]^=x; return bytes(b)
H=24; s=5*S
w("g_ram.bin",flip(g,s+H+16+0x7F1))   # one bit in a byte of memory
w("g_last.bin",flip(g,6*S-1))         # the last byte of the record
w("g_swap.bin",g[:s+H]+g[4*S+H:5*S]+g[6*S:]) # the state of another picture
w("m_btn.bin",flip(m,5*60000+30001,0x40)); w("m_btn1.bin",flip(m,9*60000-1,0x80)); w("m_short.bin",m[:-1])
P
refused build/pverify $D/g_ram.bin $D/m.bin "one bit of a guess"; refused build/pverify $D/g_last.bin $D/m.bin "last byte of a guess"; refused build/pverify $D/g_swap.bin $D/m.bin "guess of another picture"
refused build/pverify $D/g.bin $D/m_btn.bin "a button changed inside a segment"; refused build/pverify $D/g.bin $D/m_btn1.bin "a button changed in the last picture of a segment"; refused build/pverify $D/g.bin $D/m_short.bin "movie one picture short"
refused $D/skip $D/g.bin $D/m.bin "a segment left out"; refused $D/start $D/g.bin $D/m.bin "first segment not from power-on"
build/states_ $R $D/m.bin $D/g1.bin $E 1 > /dev/null; refused build/pverify $D/g1.bin $D/m.bin "all guesses from another power-on position"
[ $bad = 0 ] && echo "ALL AS EXPECTED" || { echo "SOMETHING IS WRONG"; exit 1; }

#!/bin/sh
# long steady play from the parked start until the high score is 999,900, in pieces of 16,000 frames, every piece saved; can be started again at any time
export PH=1175 XW=2 NM=1 HV=304 KB=40 KA=${KA:-200} QUIET=0 BOOST=2 OMP_NUM_THREADS=2
i=0; f=work/z5.in; while [ -f work/p$((i+1)).in ]; do i=$((i+1)); f=work/p$i.in; done
while :; do n=$(($(stat -c %s $f)/2)); a=$(bin/r_awards $f 0); echo "$(date +%H:%M:%S) piece $i frame $n: $a"
  case "$a" in *"high 999900"*) cp $f work/a0.in; echo done; exit 0;; esac
  i=$((i+1)); o=work/p$i; for s in 1 2 3 4 5; do [ -f $o.in ] || bin/r_beam $f $o $((n+16000)) 12 2 $s | tail -n 1; done
  [ -f $o.in ] || { echo "stuck after $f"; exit 1; }; truncate -s -512 $o.in; f=$o.in; done # the last 256 frames are dropped: so the state handed on is known to live on

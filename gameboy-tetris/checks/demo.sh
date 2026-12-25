#!/bin/sh
# The whole pipeline on a tiny game written for this project, so it needs no commercial ROM.
# One good movie must be accepted, seven spoiled ones rejected, and the closed theorem about the demo must build.
cd "$(dirname "$0")/.." || exit 1
lake build gbcheck || exit 1
python3 demo/mkdemo.py demo/out || exit 1
bad=0
for m in demo/out/*.gbfm; do
  if .lake/build/bin/gbcheck verify demo/out/demo.gb "$m" >demo/out/log.txt 2>&1; then r=ACCEPTED; else r=rejected; fi
  case "$(basename "$m") $r" in "good.gbfm ACCEPTED" | bad-*" rejected") ;; *) bad=1; r="$r (WRONG)";; esac
  echo "$r  $(basename "$m")"
done
[ $bad = 0 ] || { echo "demo: FAILED"; exit 1; }
lake build Closed.Demo || exit 1
echo "demo: ok"

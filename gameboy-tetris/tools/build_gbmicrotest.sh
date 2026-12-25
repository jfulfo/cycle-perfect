#!/bin/sh
# Assemble aappleby/gbmicrotest (MIT) from testdata/gbmicrotest/tests into testdata/gbmicrotest-build.
# Source text only; the repository's prebuilt ROMs are not used.
cd "$(dirname "$0")/.." || exit 1
S=testdata/gbmicrotest/tests; O=testdata/gbmicrotest-build
rm -rf $O; mkdir -p $O
for f in $S/*.s; do python3 tools/miniwla.py -DDMG $S $f $O/$(basename $f .s).gb || echo "assembly failed: $f"; done

#!/bin/sh
# Assemble mooneye's acceptance tests from testdata/mooneye-test-suite into testdata/mooneye-build.
cd "$(dirname "$0")/.." || exit 1
S=testdata/mooneye-test-suite; O=testdata/mooneye-build
rm -rf $O; mkdir -p $O
for f in $(cd $S && find acceptance -name '*.s' | sort); do
  python3 tools/miniwla.py $S/common $S/$f $O/${f%.s}.gb || echo "assembly failed: $f"
done
# the same as oam_dma/sources-GS, minus the two parts that need cartridge RAM (A000-BFFF)
sed 's/jp nc, prepare_part3/jp nc, prepare_part4/' $S/acceptance/oam_dma/sources-GS.s > $O/sources-noram.s
python3 tools/miniwla.py $S/common $O/sources-noram.s $O/extra/sources-GS-without-cart-RAM.gb

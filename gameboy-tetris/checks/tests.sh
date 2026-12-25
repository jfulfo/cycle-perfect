#!/bin/sh
# Published hardware tests and the demo game: everything that does not need the Tetris ROM. About a minute.
# The tests are other people's work and are not in this repository. Put them here first:
#   testdata/sm83/v1/              the JSON files of github.com/SingleStepTests/sm83
#   testdata/mooneye-test-suite/   github.com/Gekkio/mooneye-test-suite (source text)
#   testdata/gbmicrotest/          github.com/aappleby/gbmicrotest (source text)
# Folders that are missing are reported as skipped.
cd "$(dirname "$0")/.." || exit 1
B=.lake/build/bin
lake build || exit 1
if [ -d testdata/sm83/v1 ]; then echo "=== SingleStepTests"; $B/sm83test testdata/sm83/v1
else echo "=== SingleStepTests: SKIPPED, testdata/sm83/v1 is missing"; fi
if [ -d testdata/mooneye-test-suite ]; then
  echo "=== mooneye"; sh tools/build_mooneye.sh
  $B/mooneye $(find testdata/mooneye-build -name '*.gb' | sort) | grep -E '^(pass|FAIL)|passed'
else echo "=== mooneye: SKIPPED, testdata/mooneye-test-suite is missing"; fi
if [ -d testdata/gbmicrotest ]; then
  echo "=== gbmicrotest"; sh tools/build_gbmicrotest.sh 2>/dev/null
  $B/micro testdata/gbmicrotest-build/*.gb | grep -vE '^pass|^no result'
  for k in -1 0 1; do $B/micro shift $k $(ls testdata/gbmicrotest-build/poweron_*.gb | grep -E '_(ly|stat|div|oam|vram)_') | cut -c1-40; done
else echo "=== gbmicrotest: SKIPPED, testdata/gbmicrotest is missing"; fi
sh checks/demo.sh

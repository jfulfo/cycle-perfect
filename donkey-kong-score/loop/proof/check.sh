#!/bin/bash
# bash check.sh ROMDIR    builds the proof for the SIMPLE model from your own ROM files and compares statements and axioms with Report.expected
# ROMDIR holds the four files named in ../rom.sha1. Needs elan. About 5 minutes, one thread, 1.5 GB of memory; Lean reserves about 15 GB of addresses.
# WARNING: afterwards the folder .lake contains bytes of your ROM. Do not share it.
set -eo pipefail
rom=$(cd "$1" && pwd); cd "$(dirname "$0")"
(cd "$rom" && sed 's/ /  /' | sha1sum -c --quiet) < ../rom.sha1 || { echo "wrong or missing ROM files"; exit 1; }
export DKROM="$rom" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
rm -rf .lake
lake build
if grep -rnE "\bsorry\b|^ *axiom " DK DKL --include=*.lean; then echo "FOUND sorry or axiom"; exit 1; fi
lake env lean Report.lean > .lake/Report.txt || { cat .lake/Report.txt; exit 1; }
diff Report.expected .lake/Report.txt && echo "OK: statements and axioms are as published" || { echo "DIFFERENT from Report.expected"; exit 1; }

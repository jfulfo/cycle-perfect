#!/bin/sh
# Builds the theorem from your own cartridge dump and compares its statement and axioms with what this folder claims.
#   sh check.sh          the bound (took 197 s with 4 threads, 4.5 GB)
#   sh check.sh exact    also the two whole races run by the kernel (took 22 minutes more with 3 threads, about 2 GB each)
# WARNING: afterwards .lake/ contains the bytes of your ROM. Do not share that folder.
cd "$(dirname "$0")" || exit 1
command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan, which brings the right Lean (https://github.com/leanprover/elan, see README.md)"; exit 1; }
want=944c52de85464070a946813b050518977750e939
rom=rom/dragster_ntsc.a26
[ -f "$rom" ] || { echo "no ROM: put your own dump at rom/dragster_ntsc.a26 (see rom/README.md)"; exit 1; }
have=$(sha1sum < "$rom" | cut -c1-40)
[ "$have" = "$want" ] || { echo "wrong ROM: SHA-1 is $have, expected $want"; exit 1; }
compare() {
  lake env lean "checks/$1.lean" > ".lake/$1.txt" || { cat ".lake/$1.txt"; exit 1; }
  if diff "checks/$1.expected" ".lake/$1.txt"; then echo "OK: $1 is as published"
  else echo "DIFFERENT from checks/$1.expected"; exit 1; fi
}
lake build Dragster Statement || exit 1
compare Report
if [ "$1" = exact ]; then lake build StatementExact || exit 1; compare ReportExact; fi

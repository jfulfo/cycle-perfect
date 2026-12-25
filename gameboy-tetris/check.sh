#!/bin/sh
# Builds the theorems from your own ROM and compares their statements and axioms with what this folder claims.
#   sh check.sh          everything: every start-up state, and the simple case
#   sh check.sh simple   only the simple case: one start-up state, one explicit list of buttons
#   sh check.sh pieces   the simple case once more, with the replay cut into pieces for several cores
# Times and memory: README.md. All old results about the ROM are deleted first, so a pass is always a new one.
# WARNING: afterwards .lake/ (and local/ after `pieces`) contain bytes of your ROM. Do not share those folders.
cd "$(dirname "$0")" || exit 1
command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan, which brings the right Lean (https://github.com/leanprover/elan, see README.md)"; exit 1; }
case "$1" in ""|simple|pieces) ;; *) echo "usage: sh check.sh [simple|pieces]"; exit 1;; esac
want=74591cc9501af93873f9a5d3eb12da12c0723bbc
[ -f rom/tetris.gb ] || { echo "no ROM: put your own dump at rom/tetris.gb (see rom/README.md)"; exit 1; }
have=$(sha1sum < rom/tetris.gb | cut -c1-40)
[ "$have" = "$want" ] || { echo "wrong ROM: SHA-1 is $have, expected $want"; exit 1; }
echo "0d6535aef23969c7e5af2b077acaddb4a445b3d0df7bf34c8acef07b51b015c3  rom/tetris.gb" | sha256sum -c - || exit 1
(cd movies && sha256sum -c SHA256SUMS) || exit 1
(cd tables && sha256sum -c SHA256SUMS) || exit 1
for d in .lake/build/lib/lean .lake/build/ir; do
  rm -rf "$d/Closed" "$d"/Statement.* "$d"/StatementSimple.*
done
compare() {
  lake env lean "checks/$1.lean" > ".lake/$1.txt" || { cat ".lake/$1.txt"; exit 1; }
  if diff "checks/$1.expected" ".lake/$1.txt"; then echo "OK: $1 is as published"
  else echo "DIFFERENT from checks/$1.expected"; exit 1; fi
}
if [ "$1" = pieces ]; then
  mkdir -p local; rm -f local/tetris.snap; lake build snap || exit 1
  .lake/build/bin/snap rom/tetris.gb movies/tetris-loop.gbfm 8 local/tetris.snap || exit 1
  lake build Closed.TetrisPieces || exit 1; compare ReportPieces; exit
fi
lake build StatementSimple || exit 1
compare ReportSimple
[ "$1" = simple ] && exit
lake build Statement Closed.AnyExamples || exit 1
compare Report

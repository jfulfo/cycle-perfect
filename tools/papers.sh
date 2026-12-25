#!/bin/sh
# Builds paper.pdf in every project that has a paper.tex. Needs pdflatex.
cd "$(dirname "$0")/.." || exit 1
bad=0
for t in */paper.tex; do
  d=$(dirname "$t"); out=$(mktemp -d)
  (cd "$d" && for i in 1 2 3; do SOURCE_DATE_EPOCH=0 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out" paper.tex >"$out/run.txt" 2>&1 || exit 1; done) ||
    { echo "$t: FAILED"; tail -n 25 "$out/run.txt"; bad=1; continue; }
  grep -E "undefined|Overfull|Missing character" "$out/paper.log"
  cp "$out/paper.pdf" "$d/paper.pdf"; echo "$d/paper.pdf: $(grep -o '([0-9]* page[s]*' "$out/paper.log" | tr -d '(')"
  rm -r "$out"
done
exit $bad

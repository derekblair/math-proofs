#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
j="$base/../tokushige-k11-joint-fibers"
c="$base/../tokushige-k11-balanced-coarsening"
g="$base/../tokushige-k11-size-two-three-mergers"
d="$base/../tokushige-k11-double-singleton"
sp="$base/../tokushige-k11-split-transfers"
orth="$base/../tokushige-k11-shared-orthogonal-multiway-transfers"
prev="$base/../tokushige-k11-three-independent-fragments"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$base/witness.tar.gz"
cp "$base/"{111.log,211.log,HARD.log} .
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$base/validate.py" "$prev/REMAINING.tsv" FINAL-REMAINING.tsv "$c/CLOSURE.tsv" "$orth/orth.log" >scope.log 2>remaining.tsv
diff -u "$base/SCOPE.log" scope.log
diff -u "$base/REMAINING.tsv" remaining.tsv
for m in 111 211; do
 test -s "$m.tsv" || continue
 case "$m" in 111) j=three;; 211) j=triple211;; esac
 for k in "$j" "$j-literal"; do
  node --max-old-space-size=500 "$base/$k.js" "$m.tsv" known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | cut -f1-6 | diff -u "$base/$m.log" -
 done
done
python3 "$base/union-builder.py" "$orth" "$base"
for k in three three-literal; do
 ORTHOGONAL="$orth/orth.tsv" node --max-old-space-size=500 "union-$k.js" HARD.tsv known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | diff -u "$base/HARD.log" -
done

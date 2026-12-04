#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
j="$PWD/../tokushige-k11-joint-fibers"
c="$PWD/../tokushige-k11-balanced-coarsening"
g="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
sp="$PWD/../tokushige-k11-split-transfers"
pol="$PWD/../tokushige-k11-correlated-phase-pools"
tri="$PWD/../tokushige-k11-correlated-triples"
first="$PWD/../tokushige-k11-two-pair-conditional"
mix="$PWD/../tokushige-k11-pair-and-signed-extension"
sg="$PWD/../tokushige-k11-signed-frontier"
third="$PWD/../tokushige-k11-third-conditional-pair"
opp="$PWD/../tokushige-k11-opposite-exact-retally"
cross="$PWD/../tokushige-k11-cross-suffix"
frag="$PWD/../tokushige-k11-simultaneous-fragment-transfers"
post="$PWD/../tokushige-k11-shared-orthogonal-multiway-transfers"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$base/inputs.tar.gz"
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$sp/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split.log
python3 "$base/validate.py" "$base" . FINAL-REMAINING.tsv split.log "$c/CLOSURE.tsv" "$pol" "$tri" "$first" "$mix" "$sg" "$third" "$opp" "$cross" "$frag" "$post" > scope.log 2> remaining.tsv
diff -u "$base/SCOPE.log" scope.log
diff -u "$base/REMAINING.tsv" remaining.tsv
for m in pair fresh; do
 for ckr in general literal; do
  node --max-old-space-size=850 "$base/$ckr.js" "$m.tsv" known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | cut -f1-7 | diff -u "$base/$m.log" -
 done
done

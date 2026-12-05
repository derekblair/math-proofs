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
parent="$base/../tokushige-k11-general-fragment-retally"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
tar -xzf "$base/witness.tar.gz"
cp "$base/COVERAGE.tsv" .
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$base/validate.py" "$parent/REMAINING.tsv" FINAL-REMAINING.tsv "$c/CLOSURE.tsv" >scope.log 2>remaining.tsv
diff -u "$base/SCOPE.log" scope.log
diff -u "$base/REMAINING.tsv" remaining.tsv
for t in three three-literal; do
 node --max-old-space-size=850 "$base/$t.js" WITNESS.tsv known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | cut -f1-6 | diff -u "$base/COVERAGE.tsv" -
done

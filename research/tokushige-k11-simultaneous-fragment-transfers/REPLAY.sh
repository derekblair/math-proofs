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
mixed="$PWD/../tokushige-k11-pair-and-signed-extension"
sg="$PWD/../tokushige-k11-signed-frontier"
third="$PWD/../tokushige-k11-third-conditional-pair"
opp="$PWD/../tokushige-k11-opposite-exact-retally"
cross="$PWD/../tokushige-k11-cross-suffix"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$sp/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split.log
python3 "$base/select.py" FINAL-REMAINING.tsv "$c/CLOSURE.tsv" split.log "$pol/ONE-POSITIVE.tsv" "$pol/PAIR-POSITIVE.tsv" "$tri/POSITIVE.tsv" "$tri/TRIPLE-ALL.tsv" "$first/FIRST-TWO-COLD.log" "$mixed/TWO-COLD.log" "$mixed/SIGNED-COLD.log" "$sg/COLD.log" "$third/THIRD-TWO-COLD.log" "$opp/OPPOSITE-COLD.log" "$cross/CROSS-COLD.log" > TWO-FRAGMENT-INPUT.tsv
sha256sum -c "$base/INPUT.sha256" >&2
if [[ ${1:-} == --pilot ]]; then
  head -n 20 TWO-FRAGMENT-INPUT.tsv > shard-00
  head -n 20 "$base/COVERAGE.tsv" > target
else
  split -l 120 -d TWO-FRAGMENT-INPUT.tsv shard-
  cp "$base/COVERAGE.tsv" target
fi
for code in two-fragment two-fragment-literal; do
  jobs=()
  for shard in shard-??; do
    (node --max-old-space-size=850 "$base/$code.js" "$shard" known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | cut -f1-6 > "$shard.$code") &
    jobs+=("$!")
  done
  for job in "${jobs[@]}"; do wait "$job"; done
  cat shard-??."$code" | diff -u target -
done
python3 "$base/summary.py" "$base/COVERAGE.tsv" | diff -u "$base/SCOPE.log" -

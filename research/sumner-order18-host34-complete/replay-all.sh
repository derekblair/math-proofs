#!/usr/bin/env bash
# Use an empty or new work directory. Files generated there can exceed 200 MB.
set -euo pipefail
src="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
work="${1:-$src/replay-data}"
mkdir -p -- "$work"; work="$(cd -- "$work" && pwd)"
[[ "$work" != "$src" ]] || { echo 'Choose a separate data directory.' >&2; exit 2; }
cd -- "$work"
export LC_ALL=C
if [[ ! -f SK17.txt ]]; then node "$src/dump-sk-centroid.js" > inventory.log; fi
cp "$src/SIGNED-ACCEPTANCE.tsv" .
python3 "$src/check-shapes.py" > SHAPES.log
python3 "$src/independent-signed-census.py" > SIGNED-INDEPENDENT.log
sha256sum --quiet --check "$src/INPUTS.sha256"
export KERNEL="$src/adaptive15.js"
run_window() {
  local h="$1" widths="$2" input="$3" stem="$4" driver="$5"
  SKEL="SK$L.txt" SKCOUNT="$(wc -l <"SK$L.txt")" SEATS=34 MAX="$h" WIDTHS="$widths" IN="$input" OUT="$stem.open" \
    node --max-old-space-size=2200 "$src/$driver" > "$stem.log" 2> "$stem.progress"
}
for L in 8 9 10 11 12 13 14 15 16; do
  t="M34-L$L"
  g++ -O3 -std=c++17 -DLEAF_COUNT="$L" "$src/leaf-stratum.cpp" -o "leaf$L"
  g++ -O3 -std=c++17 -DLEAF_COUNT="$L" "$src/score-repair.cpp" -o "score$L"
  ./"leaf$L" "SK$L.txt" 34 > "$t.raw" 2> "$t-coarse.log"
  ./"score$L" "SK$L.txt" "$t.raw" > "$t.score-residual" 2> "$t-score.log"
  if (( L == 16 )); then test ! -s "$t.score-residual"; continue; fi
  if (( L>=9 && L<=11 )); then
    d="hall-first-$L"; mkdir -p "$d"
    g++ -O3 -std=c++17 -DLEAF_COUNT="$L" "$src/hall-heart.cpp" -o "$d/hall"
    "$d/hall" "SK$L.txt" "$t.score-residual" > "$d/width6.in" 2> "$d/hall.log"
    run_window 6 3,4,5,6 "$d/width6.in" "$d/width6" adaptive-centroid.js
    test ! -s "$d/width6.open"
    continue
  fi
  run_window 6 3,4,5,6 "$t.score-residual" "$t-adaptive" adaptive-stratum.js
  mv "$t-adaptive.open" "$t-adaptive-open.ndjson"
  if (( L==8 || L==13 )); then
    prev="$t-adaptive-open.ndjson"
    for h in 7 8; do
      stem="$t-width$h"
      python3 - "$prev" <<'PY' > "$stem-in.txt"
import json,sys
for line in open(sys.argv[1]):
    x=json.loads(line); print(x['i'],x['m'])
PY
      run_window "$h" "$h" "$stem-in.txt" "$stem" adaptive-stratum.js
      mv "$stem.open" "$stem-open.ndjson"
      prev="$stem-open.ndjson"
    done
  fi
done
python3 "$src/check-replay-ledger.py" 8 12 13 14 15 16
python3 "$src/check-l8-last.py" > L8-LAST.log
python3 "$src/hall-heart.py" 12 M34-L12-adaptive-open.ndjson require > L12-HEART-HALL.log
python3 "$src/check-full.py" "$src/EXPECT.json"
sha256sum --quiet --check "$src/OUTPUTS.sha256"
echo 'ORDER18-HOST34 COMPLETE'

#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="${1:?new scratch directory}"
mkdir -p "$work";work="$(cd "$work" && pwd)"
cd "$src"
sha256sum --quiet -c SOURCE.sha256
mkdir -p bin
g++ --version > bin/COMPILER.txt
for l in $(seq 9 17); do
 for item in 'leaf-batch20 leaf-batch' 'leaf-unbatched20 leaf-cold' 'score-repair score' 'hall-heart hall' 'hall-heart-deadline deadline'; do
  read -r f op <<<"$item"
  g++ -O3 -std=c++17 -DLEAF_COUNT="$l" "$f.cpp" -o "bin/$op-$l"
 done
done
cd "$work"
node "$src/inventory20-full.js" > FULL-INVENTORY.log
python3 "$src/make-shards20.py" "$src/CENSUS20.log" 1024 > SHAPES-CHECK.log
python3 "$src/check-roster20.py" "$src/CENSUS20-GROUPED.log" > ROSTER-CHECK.log
sha256sum SK*.txt SHARDS.tsv SHAPES-CHECK.log ROSTER-CHECK.log > INPUTS20.sha256
mkdir -p runs

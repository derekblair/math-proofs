#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="${1:?order19 scratch path}"
mkdir -p "$work" "$src/bin";work="$(cd "$work" && pwd)"
cd "$src"
python3 port19.py
for l in $(seq 8 16); do
 g++ -O3 -std=c++17 -DLEAF_COUNT="$l" leaf-batch19.cpp -o "bin/leaf-$l"
 g++ -O3 -std=c++17 -DLEAF_COUNT="$l" score-repair.cpp -o "bin/score-$l"
 g++ -O3 -std=c++17 -DLEAF_COUNT="$l" hall-heart.cpp -o "bin/hall-$l"
done
cd "$work"
node "$src/inventory19-full.js" > INVENTORY.log
python3 "$src/make-shards19.py" "$src/CENSUS19.log" 2000 > SHAPES-CONTROL.log
sha256sum SK*.txt SHARDS.tsv SHAPES-CONTROL.log > INPUTS19.sha256
mkdir -p runs

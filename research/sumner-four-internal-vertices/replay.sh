#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum --quiet -c FILES.sha256
D=$(mktemp -d /tmp/four-heart-replay.XXXXXX)
trap 'rm -rf "$D"' EXIT
timeout 30s python3 generate-models.py > "$D/words"
cmp WORDS456.txt "$D/words"
for s in capped456 star-inside456; do
  timeout 30s g++ -O3 -std=c++17 "$s.cpp" -o "$D/$s"
done
timeout 30s "$D/capped456" --open > "$D/path"
timeout 30s "$D/star-inside456" --open > "$D/star"
cmp PATH-LOG.txt "$D/path"
cmp STAR-LOG.txt "$D/star"
timeout 30s python3 final-check.py
timeout 30s python3 independent.py "$D"
for s in capped456 star-inside456; do
  timeout 30s g++ -O3 -std=c++17 "$D/$s.cpp" -o "$D/alt-$s"
done
timeout 30s "$D/alt-capped456" --open > "$D/alt-path"
timeout 30s "$D/alt-star-inside456" --open > "$D/alt-star"
cmp PATH-LOG.txt "$D/alt-path"
cmp STAR-LOG.txt "$D/alt-star"
echo 'Both symbolic coverage ledgers identically verified with independent subset-Hall side arithmetic'

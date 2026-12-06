#!/bin/sh
set -eu
if [ "${1:-}" = --fetch ]; then
 for n in 30 32; do
  curl -fLsS "https://houseofgraphs.org/data/snarks/Generated_graphs.$n.04.sn.cyc4.g6.gz" > "$n.g6.gz"
 done
 curl -fLsS 'https://houseofgraphs.org/data/snarks/oddness4/snarks_44.04.oddness4.cyc4.g6' > 44-odd4.g6
 for id in 57244 57278 1427; do
  curl -fLsS "https://houseofgraphs.org/api/graphs/$id" > "HoG-$id.json"
 done
fi
sha256sum -c SHA256SUMS
sha256sum -c UPSTREAM.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 make_large_inputs.py > "$d"/large-seeds.in
cmp "$d"/large-seeds.in large-seeds.in
for name in census unicycle large_multi; do c++ -std=c++20 -O3 "$name.cpp" -o "$d"/"$name"; done
"$d"/large_multi < large-seeds.in > "$d"/large.log
cmp "$d"/large.log LARGE-SEEDS.log
gzip -dc 30.g6.gz | "$d"/unicycle > "$d"/uni.log
cmp "$d"/uni.log UNICYCLE-30.log
gzip -dc 32.g6.gz | "$d"/census > "$d"/census.log
cmp "$d"/census.log CENSUS-32.log

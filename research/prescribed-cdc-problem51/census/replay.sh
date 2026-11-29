#!/bin/sh
set -eu
# Fetch unchanged read-only catalogue and paper assets.
case "${1:-}" in
  --fetch)
    for n in 10 18 20 22 24 26 28; do
      curl -fLsS "https://houseofgraphs.org/data/snarks/Generated_graphs.$n.04.sn.cyc4.g6" > "$n.g6"
    done
    curl -fLsS 'https://houseofgraphs.org/data/snarks/Generated_graphs.30.04.sn.cyc4.g6.gz' > 30.g6.gz
    curl -fLsS 'https://arxiv.org/pdf/1711.10614v2' > hoch.pdf ;;
esac
sha256sum -c SHA256SUMS
sha256sum -c UPSTREAM.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp qstar.json "$d"/expected.json
python3 extract_q.py
cmp qstar.json "$d"/expected.json
python3 qstar_regression.py > "$d"/old.log
cmp "$d"/old.log DASHED-QSTAR.log
python3 independent_small.py > "$d"/small.log
cmp "$d"/small.log SMALL-PY.log
python3 verify_one_mark.py > "$d"/onepy.log
cmp "$d"/onepy.log ONE-MARK-PY.log
for target in census large one_mark unicycle; do c++ -std=c++20 -O3 "$target.cpp" -o "$d"/"$target"; done
"$d"/one_mark > "$d"/one.log
cmp "$d"/one.log ONE-MARK.log
"$d"/large < qstar.in > "$d"/q.log
cmp "$d"/q.log QSTAR.log
for n in 10 18 20 22 24 26 28; do "$d"/unicycle < "$n.g6"; done > "$d"/uni.log
cmp "$d"/uni.log UNICYCLE-28.log
{
 for n in 10 18 20 22 24 26 28; do "$d"/census < "$n.g6"; done
 gzip -dc 30.g6.gz | "$d"/census
} > "$d"/census.log
cmp "$d"/census.log CENSUS-30-ALL.log

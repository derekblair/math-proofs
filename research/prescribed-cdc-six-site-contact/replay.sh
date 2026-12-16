#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in profile-basis independent distinct; do
 "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"
done
./profile-basis 32 20000000 | tee producer.log
grep -F 'COMPLETE 144108 joins 49 historical, counts 1/6 1/15 1/60 2/225 6/2430 22/8505; full marginals min 7/11 over 22; full/full minima 28/30 via 187110 probes' producer.log
printf '%s\n' 'bba7e01690e31d53d8bc9b8a70b2dc3de76b3733d34b00168d01fa3507667d80  MARGINAL.out' | sha256sum -c -
./independent MARGINAL.out
./distinct
"${LEAN:-lean}" "$D/PathFive.lean"
echo 'EXACT FULL-FORK MARGINAL AND SIX-SITE CONTACT REPLAY COMPLETE'

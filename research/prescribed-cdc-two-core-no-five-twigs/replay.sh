#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in producer independent; do "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"; done
./producer 1000000 | tee producer.log
grep -F 'COMPLETE full-six always gives a good plane, 103770 terminal probes' producer.log
./independent | tee independent.log
grep -F '194573 joins and 737161 no-failure terminals; 6216 explicit neighborhood algebra checks' independent.log
python3 "$D/geometry.py"
"${LEAN:-lean}" "$D/Neighborhood.lean"
echo 'ALL SUPPORT-FIVE TWO-BRANCH PATH CONTACT CHECKS COMPLETE'

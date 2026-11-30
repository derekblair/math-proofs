#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$D"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for f in colour4 raw verify85 tip point-audit checkproj4; do
    "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"
done
./colour4 states.txt labelled.txt transitions.txt recipes.txt
python3 "$D/checks.py" states.txt
./checkproj4 | tee min24.log
grep -F '102 transitions 75816; three or more dirty 4 min 24' min24.log
./tip > tip.log
grep -v '^RAW ' tip.log
grep -F 'ALL fully dirty coarsened terminal labelled 3 functional orbits 0' tip.log
./point-audit tip.log
"${LEAN:-lean}" "$D/NarrowAncestor.lean"
./raw states.txt 300000000 15000 85 > producer.log
tail -1 producer.log
grep -F 'COMPLETE exact proper5' producer.log
printf '%s\n' '22b0dcd21bb011c9cb392fbac8a35a4c521c8ee458efd4cb1c63bd32dbc1184a  POINTED.out' | sha256sum -c -
python3 "$D/report.py" POINTED.out
./verify85 POINTED.out states.txt
echo 'ALL PROPER DESCENDANT WIDTH GATES REPLAY COMPLETE'

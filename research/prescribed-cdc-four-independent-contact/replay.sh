#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
mode=all
if [[ $# != 0 ]]; then
 [[ $# == 2 && "$1" == --cache ]]; cache=$(cd -- "$2" && pwd); mode=cache
fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in conditional-fast conditional-audit; do
 "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"
done
python3 "$D/conditional-check.py"
"${LEAN:-lean}" "$D/PathFive.lean"
"${LEAN:-lean}" "$D/ConditionalPalette.lean"
if [[ $mode == all ]]; then
 for r in 1 2 3; do
  ./conditional-fast "$r" 340000000 >"producer$r.log"
  tail -1 "producer$r.log"
 done
else
 cp "$cache"/COND{1,2,3}.out .
fi
sha256sum -c "$D/DATA.sha256"
for r in 1 2 3; do
 ./conditional-audit "$r" "COND$r.out" | tee "independent$r.log"
done
grep -F 'full 639 min D/E 11/12 full/full min 53/55' independent1.log
grep -F 'full 2373 min D/E 11/11 full/full min 47/54' independent2.log
grep -F 'full 3412 min D/E 10/12 full/full min 48/56' independent3.log
echo 'EXACT FOUR-INDEPENDENT-ARM CONTACT REPLAY COMPLETE'

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-g++}
python3 two-flip-screen.py >"$tmp/two.log"
cat "$tmp/two.log"
test "$(grep -Ec ' 130816 0 0 \[\]$' "$tmp/two.log")" = 5
"$cxx" -std=c++20 -O3 -Wall -Wextra local-flips.cpp -o "$tmp/local"
for id in 0 1 2 3 4; do
    "$tmp/local" ../five-seed/seeds.txt "$id" 6 >"$tmp/$id.log"
    cat "$tmp/$id.log"
    if (( id < 3 )); then
        grep -qx 'legal4 45 mixed-mod8 0' "$tmp/$id.log"
        grep -qx 'legal6 120 mixed-mod8 0' "$tmp/$id.log"
    else
        grep -qx 'legal4 0 mixed-mod8 0' "$tmp/$id.log"
        grep -qx 'legal6 0 mixed-mod8 0' "$tmp/$id.log"
    fi
    if grep -q 'balanced after modulation' "$tmp/$id.log"; then exit 1; fi
done
"$cxx" -std=c++20 -O3 -Wall -Wextra slice-recombination.cpp -o "$tmp/slices"
"$tmp/slices" ../five-seed/seeds.txt >"$tmp/slices.log"
cat "$tmp/slices.log"
grep -qx 'pairs 13058605 prequalified translations 611430898 feasible 2564 balanced 0 minimum equality gap 4' "$tmp/slices.log"
"$cxx" -std=c++20 -O3 -Wall -Wextra slice-one-flip-repair.cpp -o "$tmp/repair"
"$tmp/repair" ../five-seed/seeds.txt >"$tmp/repair.log"
cat "$tmp/repair.log"
grep -qx 'pairs 13058605 translations 1252149549 early repair failures 1314148 ready 2564 feasible 0 balanced 0' "$tmp/repair.log"
"$cxx" -std=c++20 -O3 -Wall -Wextra slice-two-flips-one-side.cpp -o "$tmp/repair-one"
"$tmp/repair-one" ../five-seed/seeds.txt >"$tmp/repair-one.log"
cat "$tmp/repair-one.log"
grep -qx 'pairs 13058605 translations 1252149549 early repair failures 481938 ready 2564 feasible 0 balanced 0' "$tmp/repair-one.log"

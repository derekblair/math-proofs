#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
"${CXX:-g++}" -O3 -std=c++17 "$here/dense.cpp" -o dense
"${CXX:-g++}" -O3 -std=c++17 "$here/exact.cpp" -lgmpxx -lgmp -o exact
./dense 5 0 2> prior.txt
grep -F 'rows 290226 byOpp 5:128841 6:107752 7:44447 8:8264 9:889 10:33' prior.txt
for k in 6 7 8; do
  ./dense "$k" 18446744073709551615 2>"generator$k.txt" | tee "rows$k.txt" | ./exact >"unresolved$k.txt" 2>"exact$k.txt"
  test ! -s "unresolved$k.txt"
  case "$k" in
    6) expected=555650;;
    7) expected=2079088;;
    8) expected=13507737;;
  esac
  grep -F "rows $expected balanced-anchor $expected unresolved 0 " "exact$k.txt"
done
python3 "$here/audit-dense.py" rows8.txt ./exact 29 8
"${CXX:-g++}" -O3 -std=c++17 "$here/split.cpp" -o split
for r in "0 26000 58926582" "26000 52000 13991696" "52000 77513 7650482"; do
  read -r lo hi expected <<< "$r"
  ./split 9 18446744073709551615 "$lo" "$hi" 2>"generator9-$lo.txt" |
    ./exact >"unresolved9-$lo.txt" 2>"exact9-$lo.txt"
  test ! -s "unresolved9-$lo.txt"
  grep -F "rows $expected balanced-anchor $expected unresolved 0 " "exact9-$lo.txt"
done
printf '%s\n' '197438 1465210326' > literal32.txt
python3 "$here/audit-dense.py" literal32.txt ./exact 32 9
for r in "0 4000 80620652" "4000 12000 72905355" "12000 22000 57228628" "22000 48000 53588880" "48000 68000 68236067" "68000 138544 51242127"; do
  read -r lo hi expected <<< "$r"
  ./split 10 18446744073709551615 "$lo" "$hi" 2>"generator10-$lo.txt" |
    ./exact >"unresolved10-$lo.txt" 2>"exact10-$lo.txt"
  test ! -s "unresolved10-$lo.txt"
  grep -F "rows $expected balanced-anchor $expected unresolved 0 " "exact10-$lo.txt"
done
printf '%s\n' '18088766 2165800958' > literal35.txt
python3 "$here/audit-dense.py" literal35.txt ./exact 35 10

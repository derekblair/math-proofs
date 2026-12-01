#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
compile() { g++ -std=c++17 -O3 "$2" -o "$work/$1"; }
stage() {
  local dir=$1 label=$2
  mkdir -p "$work/$label"
  cp "$root/$dir/"*.py "$work/$label/"
  (
   cd "$work/$label"
   python3 -u regions.py > region.log
   python3 -u encode.py | "$work/$label.bin"
  )
}
expect() {
  local got=$1 want=$2
  diff -u <(printf '%s\n' "$want") "$got"
}
compile four_raw.bin four/ledger.cpp
stage four four_raw > "$work/four_raw.log"
diff -u four/EXPECTED_RAW.log "$work/four_raw.log"
tail -3 "$work/four_raw.log"
python3 -u check_ledger.py "$work/four_raw.log"
compile five_raw.bin five/solve.cpp
stage five five_raw > "$work/five_raw.log"
expect "$work/five_raw.log" $'1 1980 68324400 0\n2 5041 199676947 0\n3 19296 284313888 0'
cat "$work/five_raw.log"
compile diamond.bin four/comp.cpp
stage four diamond > "$work/diamond.log"
expect "$work/diamond.log" $'1 0 0 0\n2 321 13383 0\n3 6336 21312 0'
printf 'Colored diamond:\n'; cat "$work/diamond.log"
compile tail5.bin tail5/comp.cpp
stage tail5 tail5 > "$work/tail5.log"
expect "$work/tail5.log" $'1 388 7104 0\n2 0 0 0\n3 0 0 0'
printf 'Colored five-face tail:\n'; cat "$work/tail5.log"
compile tail6.bin tail6/comp.cpp
stage tail6 tail6 > "$work/tail6.log"
expect "$work/tail6.log" $'1 5984 220272 0\n2 0 0 0\n3 0 0 0'
printf 'Colored six-face tail:\n'; cat "$work/tail6.log"

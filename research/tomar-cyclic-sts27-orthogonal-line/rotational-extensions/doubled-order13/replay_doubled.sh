#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ORIG="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export PYTHONOPTIMIZE=0
cp doubled_generate.py check_doubling.py gen_doubled_lean.py all_lines.cpp "$W/"
cd "$W"
python3 doubled_generate.py
python3 check_doubling.py mixed/doublingall
"${CXX:-g++}" -std=c++20 -O3 all_lines.cpp -o all_lines
> cxx.log
for p in mixed/doublingall/*.sts; do ./all_lines "$p" >> cxx.log; done
test "$(wc -l < cxx.log)" = 28
test "$(grep -c ' result 0 0 0 0$' cxx.log)" = 28
python3 gen_doubled_lean.py mixed/doublingall > DoubledThirteen.lean
cmp DoubledThirteen.lean "$ORIG/DoubledThirteen.lean"
"${LEAN:-lean}" DoubledThirteen.lean

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export PYTHONOPTIMIZE=0
cp generate_2rot.cpp firstline_scan.cpp independent_point.py affine_isom.py compare_scans.py gen_terminal_lean.py "$W/"
cd "$W"
for s in generate_2rot firstline_scan; do "${CXX:-g++}" -O3 -std=c++20 "$s.cpp" -o "$s"; done
./generate_2rot cases 2> generation.log
cat generation.log
grep -q 'canonical choices 1640, exact nodes 6516459, raw 14520, canonical systems 657' generation.log
./firstline_scan cases/*.sts > cxx.log
python3 independent_point.py cases terminal.json > py.log
tail -1 py.log
python3 compare_scans.py cxx.log py.log terminal.json
python3 affine_isom.py cases/000583.sts 177 > aff.json
python3 gen_terminal_lean.py cases terminal.json aff.json > Rotational657.lean
cmp Rotational657.lean "$R/Rotational657.lean"
"${LEAN:-lean}" Rotational657.lean

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export PYTHONOPTIMIZE=0
cp gen_nets.py gen_scalar_td.py gen_z9_td.py gen_linear_cross.py gen_group_terminal.py gen_linear_pair_lean.py scalar_obstruction.cpp td_linear_align.cpp "$W/"
cd "$W"
python3 gen_nets.py
python3 gen_scalar_td.py
python3 gen_z9_td.py
python3 gen_linear_cross.py
cmp scalar.TD linear_cross/F3-4.TD
for a in 1 4 7; do cmp "cyclic_$a.TD" "linear_cross/Z9-$a.TD"; done
for s in scalar_obstruction td_linear_align; do
 "${CXX:-g++}" -std=c++20 -O3 "$s.cpp" -o "$s"
 "${CXX:-g++}" -std=c++20 -O3 -DSCALAR_INDEPENDENT "$s.cpp" -o "$s-ctrl"
done
./scalar_obstruction scalar.TD > elem.run
./scalar_obstruction-ctrl scalar.TD > elem.control
for a in 1 4 7; do
 ./scalar_obstruction "cyclic_$a.TD" 0 all > "cyclic$a.run"
 ./scalar_obstruction-ctrl "cyclic_$a.TD" 0 all > "cyclic$a.control"
done
for i in {0..3}; do
 ./td_linear_align "linear_cross/F3-$i.TD" > "F3-NONSCALAR-ALIGN-$i.log"
 ./td_linear_align-ctrl "linear_cross/F3-$i.TD" > "F3-NONSCALAR-ALIGN-CTRL-$i.log"
done
python3 gen_group_terminal.py > GroupTripled.lean
python3 gen_linear_pair_lean.py F3-NONSCALAR-ALIGN-{0,1,2,3}.log > LinearPair.lean
cmp GroupTripled.lean "$R/GroupTripled.lean"
cmp LinearPair.lean "$R/LinearPair.lean"
"${LEAN:-lean}" GroupTripled.lean
"${LEAN:-lean}" LinearPair.lean

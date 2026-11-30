#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
out="${1:?give a fresh output directory for the exact replay}"
mkdir "$out"
cd "$out"
export TMPDIR="$PWD"
"${CXX:-g++}" -O3 -std=c++20 "$src/six-shore.cpp" -o six-shore
"${CXX:-g++}" -O3 -std=c++20 "$src/join.cpp" -o join
for n in 6 7 8 9; do
  ./six-shore "$n" 0 100000 > "profiles-$n.txt" 2>"status-$n.txt"
done
grep -Fx 'processed 116 distinct profiles 88' status-6.txt
grep -Fx 'processed 897 distinct profiles 499' status-7.txt
grep -Fx 'processed 7828 distinct profiles 3712' status-8.txt
grep -Fx 'processed 76315 distinct profiles 32022' status-9.txt
for tag in "6 9 85454012 90173952" "7 8 56368080 59273216" "7 9 490793320 511327296" \
           "8 8 424089372 440926208" "8 9 3684818956 3803701248"; do
  read -r a b j p <<< "$tag"
  ./join "profiles-$a.txt" "profiles-$b.txt" 100000 > "join-$a-$b.txt"
  grep -Fx "terminal variants 32 joined $j proposed $p best 16" "join-$a-$b.txt"
done
python3 "$src/audit-six.py" .
python3 "$src/parity-rank.py" .

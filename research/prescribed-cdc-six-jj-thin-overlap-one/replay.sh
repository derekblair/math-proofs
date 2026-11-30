#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in minima A B-DENSE ORB index; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/A" "$input" >"$D/a.txt" 2>"$D/a.log"
cat "$D/a.log"
grep -Fx 'common omitted pair cap-free lower input 164 x 17595; nonboth-full 61511' "$D/a.log"
[[ $(awk 'NR==1{a=$9;b=$10} $9<a{a=$9} $10<b{b=$10} END {print a,b}' "$D/a.txt") == '82 127' ]]
"$D/ORB" "$D/a.txt" >"$D/orb.txt" 2>"$D/orb.log"
cat "$D/orb.log"
grep -Fx 'preorbits minima 19432/61511' "$D/orb.log"
[[ $(wc -l <"$D/orb.txt") == 1225770 ]]
"$D/minima" "$input" 1 >"$D/minima.txt"
"$D/B-DENSE" "$D/minima.txt" 82 127 >"$D/b.txt" 2>"$D/b.log"
cat "$D/b.log"
grep -Fx 'singleton feasible oriented lower joins 56034342, nonfull paired codes 170150, small 1824469, min 42,47' "$D/b.log"
"$D/index" "$D/orb.txt" "$D/b.txt" | tee "$D/terminal.log"
grep -Fx 'indexed overlap-one terminal 1225770 x 170150; filtered by sizes 140581, sparse queries 29569, shortlist sum 140703, max 369, residual 0' "$D/terminal.log"
python3 -B audit_opposite_overlap_one.py
"${LEAN:-lean}" OppositeArmPair.lean
"${LEAN:-lean}" Dominance.lean

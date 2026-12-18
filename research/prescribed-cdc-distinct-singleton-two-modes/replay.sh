#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
R="${RESEARCH_ROOT:-..}"
check(){ printf '%s  %s\n' "$1" "$2" | sha256sum -c; }
if (( $# )); then cat "$1" >"$T/four"; else cat "$R"/prescribed-cdc-four-circuit/states-* >"$T/four"; fi
check 92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7 "$T/four"
if (( $# == 2 )); then
  if [[ "$2" == *.tar.gz ]]; then
    check ca9cf11a5753b15ccb79a83287a726b54af8e480e113d7bf1910b699bdc70a3d "$2"
    tar xOf "$2" ordinary_profiles.txt > "$T/ordinary"
  else cat "$2" > "$T/ordinary"; fi
else
  F="$R/prescribed-cdc-robust-five/fast.cpp"
  E="$R/prescribed-cdc-robust-five-terminal-lean/export.cpp"
  check c2fbd7c2e811bb38d076d509123b82b99e4cafe2b80b9bf3a97c789163f115dd "$F"
  check 24e856eb774e70a33c8df13d3719d13206439a21e9433452b42b00cd0d8efb88 "$E"
  "${CXX:-g++}" -O3 -std=c++20 "$F" -o "$T/fast"
  "${CXX:-g++}" -O3 -std=c++20 "$E" -o "$T/export"
  timeout 900s "$T/fast" 10000 "$T/states" 2>"$T/fast.log"
  check 53e60882751f5e93c24a75ee31e157de17d271625bcb3430d4c3f3678007b99f "$T/states"
  timeout 900s "$T/export" "$T/states" "$T/ordinary" 2>"$T/export.log"
fi
check 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$T/ordinary"
for k in THIN RICH; do
 "${CXX:-g++}" -O3 -std=c++20 "CORE-2-DIFF-FIVE-$k-TARGET.cpp" -o "$T/$k"
done
"${CXX:-g++}" -O3 -std=c++20 backward/EDGE-MONO-RICH-BACK.cpp -o "$T/back"
for j in 1 2; do
 timeout 70s "$T/RICH" "$T/ordinary" "$j" > "$T/r$j" 2>"$T/r$j.log"
 (ulimit -v 850000; timeout 150s "$T/back" "$T/ordinary" "$T/r$j" "$T/r$j.ghosts" >"$T/r$j.out" 2>"$T/r$j.back")
 test ! -s "$T/r$j.ghosts"
done
check 635a8a8e5563c0eb668fac3264c23378d34f766312006d45b3b63ff31df1f204 "$T/r1"
check 67cd8b14071815fea6236b82520ed1a2b165eac70564f853049cef2a2096515f "$T/r2"
grep -x 'DONE states 1837 checks 495288652 color 0 cut root 0 adv 0 states 0' "$T/r1.back"
grep -x 'DONE states 623 checks 282097605 color 0 cut root 0 adv 0 states 0' "$T/r2.back"
for j in 1 0 2; do
 timeout 90s "$T/THIN" "$T/ordinary" "$j" > "$T/t$j" 2>"$T/t$j.log"
done
check 71712099e4f213d4d01c976cacf999091904a9a4ee824dddd89c524b4195bd69 "$T/t1"
check f39a4590d9ff209b8652778df65249c73d6d0c7c42fb19ade61ec0a51aaefe41 "$T/t0"
check 07525e1d36847e76e44fd74e79eb68b7ad52b6d68f3a004e5aa0e05af94d9bf1 "$T/t2"
grep -x 'DONE 16285 scalar viable 2306 thin ghosts 0 rich 1581 distinct 1065' "$T/t1.log"
grep -x 'DONE 16285 scalar viable 8979 thin ghosts 0 rich 8068 distinct 4221' "$T/t0.log"
grep -x 'DONE 65140 scalar viable 9279 thin ghosts 0 rich 5639 distinct 1909' "$T/t2.log"
"${LE:-lean}" TwoRich.lean
"${LE:-lean}" RootDemand.lean
"${LE:-lean}" ReverseCut.lean
python3 EDGE-SMALL-DATA.py "$T/four" > "$T/profiles" 2> "$T/profiles.log"
grep -x 'counts 3 58 9011' "$T/profiles.log"
for k in THIN RICH; do
 "${CXX:-g++}" -O3 -std=c++20 "CORE-2-DIFF-FIVE-$k-TWO-LOW.cpp" -o "$T/$k-2"
done
for j in 3 5 6 12; do
 timeout 110s "$T/THIN-2" "$T/ordinary" "$j" "$T/profiles" > "$T/u$j" 2>"$T/u$j.log"
done
grep -x 'DONE 16285 scalar viable 15260 thin ghosts 0 rich 9853 distinct 5978' "$T/u3.log"
grep -x 'DONE 65140 scalar viable 62743 thin ghosts 0 rich 37589 distinct 12457' "$T/u5.log"
grep -x 'DONE 65140 scalar viable 8128 thin ghosts 0 rich 4594 distinct 1314' "$T/u6.log"
grep -x 'DONE 97710 scalar viable 12971 thin ghosts 0 rich 7934 distinct 1371' "$T/u12.log"
timeout 110s "$T/RICH-2" "$T/ordinary" 12 "$T/profiles" > "$T/r12" 2>"$T/r12.log"
check 4b41fb5aa256a3ad5aaae2ec7a76e22188467c77eca177ceda7c599a96f8e0c8 "$T/r12"
grep -x 'DONE 275640 scalar viable 38562 rich 1588 distinct 344' "$T/r12.log"
(ulimit -v 850000; timeout 150s "$T/back" "$T/ordinary" "$T/r12" "$T/r12.ghosts" >"$T/r12.out" 2>"$T/r12.back")
test ! -s "$T/r12.ghosts"
grep -x 'DONE states 250 checks 115749965 color 2 cut root 0 adv 0 states 0' "$T/r12.back"

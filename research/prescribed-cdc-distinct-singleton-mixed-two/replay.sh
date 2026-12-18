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
python3 EDGE-SMALL-DATA.py "$T/four" > "$T/profiles" 2> "$T/profiles.log"
grep -x 'counts 3 58 9011' "$T/profiles.log"
"${CXX:-g++}" -O3 -std=c++20 CORE-2-DIFF-FIVE-THIN-TWO-LOW.cpp -o "$T/root"
"${CXX:-g++}" -O3 -std=c++20 backward/LIVE-WIDTH.cpp -o "$T/back"
for j in 3 5 6 12; do
 timeout 120s "$T/root" "$T/ordinary" "$j" "$T/profiles" > "$T/u$j" 2>"$T/u$j.log"
done
check c11dc2fed0c8a025f0450d92daa29838717b9dce04ce6784e9392a8d0784a0f1 "$T/u3"
check bfb5a70e60ef64528758dc641c9b50f59b9beb21269de1559472120b17ecc338 "$T/u5"
check f8209fb8bf61b16c0b015d4c8f9c5785933f2312553a8366c33ecf42609e7a17 "$T/u6"
check 4ad6eabf3e86c732f72e8afb9bfc53af5b41ccdd9045c07aefd0c167bc8299ae "$T/u12"
cat "$T/u3" "$T/u6" "$T/u12" > "$T/small"
check 0328a4769114bc60c46c6f7b0a7908f2a8b8dc7791f558e49ff1c141f64c27af "$T/small"
(ulimit -v 850000; timeout 300s "$T/back" "$T/ordinary" "$T/small" "$T/small.ghosts" >"$T/small.out" 2>"$T/small.log")
grep -x 'reverse demand closure 8503 visits 1705 demand probes 31840875 color probes 31840875' "$T/small.log"
grep -x 'DONE states 8503 checks 1044555365 color 7514 cut root 0 adv 0 states 0' "$T/small.log"
test ! -s "$T/small.ghosts"
(ulimit -v 850000; timeout 360s "$T/back" "$T/ordinary" "$T/u5" "$T/u5.ghosts" >"$T/u5.out" 2>"$T/u5.log")
grep -x 'reverse demand closure 11924 visits 1993 demand probes 37219275 color probes 37219275' "$T/u5.log"
grep -x 'DONE states 11924 checks 1502875826 color 5148 cut root 0 adv 0 states 0' "$T/u5.log"
test ! -s "$T/u5.ghosts"
"${LE:-lean}" RootDemand.lean
"${LE:-lean}" ReverseCut.lean

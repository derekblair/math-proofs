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
"${CXX:-g++}" -O3 -std=c++20 CORE-2-SMALL-FIVE-END-RICH-TARGET.cpp -o "$T/root"
"${CXX:-g++}" -O3 -std=c++20 backward/EDGE-MONO-RICH-BACK.cpp -o "$T/back"
while read -r k m n targetSha done; do
  if [[ -n "${CASE:-}" && "${CASE}" != "$k-$m" ]]; then continue; fi
  timeout 180s "$T/root" "$T/profiles" "$k" "$m" > "$T/targets" 2>"$T/root.log"
  test "$(wc -l < "$T/targets")" = "$n"
  check "$targetSha" "$T/targets"
  (ulimit -v 800000; timeout 250s "$T/back" "$T/ordinary" "$T/targets" "$T/ghosts" > "$T/back.out" 2> "$T/back.log")
  grep -x "$done" "$T/back.log"
  test ! -s "$T/ghosts"
done < cases.txt
"${LE:-lean}" RootDemand.lean
"${LE:-lean}" ReverseCut.lean

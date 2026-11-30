#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
check() { printf '%s  %s\n' "$1" "$2" | sha256sum -c; }
case $# in
 0)
   R="${RESEARCH_ROOT:-..}"
   A="$R/prescribed-cdc-robust-five"
   B="$R/prescribed-cdc-robust-five-terminal-lean"
   check c2fbd7c2e811bb38d076d509123b82b99e4cafe2b80b9bf3a97c789163f115dd "$A/fast.cpp"
   check 24e856eb774e70a33c8df13d3719d13206439a21e9433452b42b00cd0d8efb88 "$B/export.cpp"
   "${CXX:-g++}" -O3 -std=c++20 "$A/fast.cpp" -o "$T/fast"
   "${CXX:-g++}" -O3 -std=c++20 "$B/export.cpp" -o "$T/export"
   timeout "${REGEN_TIMEOUT:-900}s" "$T/fast" 10000 "$T/states" 2>"$T/fast.log"
   check 53e60882751f5e93c24a75ee31e157de17d271625bcb3430d4c3f3678007b99f "$T/states"
   timeout "${REGEN_TIMEOUT:-900}s" "$T/export" "$T/states" "$T/profiles" 2>"$T/export.log"
   ;;
 1)
   check ca9cf11a5753b15ccb79a83287a726b54af8e480e113d7bf1910b699bdc70a3d "$1"
   tar xOf "$1" ordinary_profiles.txt >"$T/profiles"
   ;;
 *)
   echo 'Pass zero arguments (generate from source) or exact predecessor archive' >&2; exit 2;;
esac
check 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$T/profiles"
python3 audit.py --profiles "$T/profiles"

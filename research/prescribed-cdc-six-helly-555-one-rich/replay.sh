#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
CXX=${CXX:-g++}
if (( $# == 1 )); then
  cp -- "$1" "$d/profiles.txt"
elif (( $# == 0 )); then
  base="$(realpath ../prescribed-cdc-robust-five)"
  term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
  "$CXX" -O3 -std=c++20 "$base/fast.cpp" -o "$d/fast"
  "$d/fast" 10000 "$d/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -O3 -std=c++20 "$term/export.cpp" -o "$d/export"
  "$d/export" "$d/thin.txt" "$d/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo "Expected zero arguments or the exact five-mark profiles.txt" >&2; exit 2
fi
here=$(pwd)
(cd "$d"; sha256sum -c "$here/DATA.sha256")
for a in C-AUT VTHIN555 VREFINE555 HDEMAND555 HANCH555 HTARGET555 BKROOT555; do
  "${CXX:-g++}" -O3 -std=c++20 "$a.cpp" -o "$d/$a"
done
"$d/C-AUT" "$d/profiles.txt" | grep -x '51807 0'
"$d/VTHIN555" "$d/profiles.txt" "$d/V-seeds" 2> "$d/VTHIN.log"
"$d/VREFINE555" "$d/profiles.txt" "$d/V-seeds" "$d/V-ghosts" 2> "$d/VREFINE.log"
"$d/HDEMAND555" "$d/profiles.txt" "$d/H-demands" 2> "$d/H-DEMANDS.log"
"$d/HANCH555" "$d/profiles.txt" "$d/H-demands" "$d/H-anchors" 2> "$d/HANCH.log"
"$d/HTARGET555" "$d/profiles.txt" "$d/H-anchors" "$d/H-roots" 2> "$d/HTARGET.log"
"$d/BKROOT555" "$d/profiles.txt" "$d/H-roots" "$d/H-ghosts" 2> "$d/H-BK.log"
for log in VREFINE.log H-DEMANDS.log HANCH.log HTARGET.log H-BK.log; do
  diff <(grep '^DONE' "$log") <(grep '^DONE' "$d/$log")
done
test ! -s "$d/H-ghosts"
test ! -s "$d/V-ghosts"
if [[ -n "${LEAN:-}" ]]; then
  "$LEAN" CenterMatch.lean
  "$LEAN" SupportedNonstem.lean
fi
echo COMPLETE

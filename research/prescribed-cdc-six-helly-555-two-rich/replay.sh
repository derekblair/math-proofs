#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
if (( $# == 2 )); then
  cp -- "$1" "$T/profiles.txt"
  cp -- "$2" "$T/four.txt"
elif (( $# == 0 )); then
  base="$(realpath ../prescribed-cdc-robust-five)"
  term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
  four="$(realpath ../prescribed-cdc-four-circuit)"
  cat "$four"/states-* > "$T/four.txt"
  "$CXX" -O3 -std=c++20 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -O3 -std=c++20 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo 'Expected zero arguments, or exact five-mark then four-mark tables' >&2
  exit 2
fi
here=$(pwd)
(cd "$T"; sha256sum -c "$here/DATA.sha256")
bash both-v/replay.sh "$T/profiles.txt" "$T/four.txt"
bash hv-thin/replay.sh "$T/profiles.txt"
echo COMPLETE

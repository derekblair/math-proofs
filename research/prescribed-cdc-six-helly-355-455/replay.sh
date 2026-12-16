#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
caps="$(realpath ../prescribed-cdc-four-circuit)"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-c++}
if (( $# == 1 )); then
  cp -- "$1" "$T/profiles.txt"
elif (( $# == 0 )); then
  "$CXX" -O3 -std=c++20 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -O3 -std=c++20 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo "Expected zero arguments or an exact five-mark catalogue" >&2; exit 2
fi
(cd "$T"; sha256sum -c "$term/PROFILES.sha256")
cat "$caps"/states-* > "$T/small4.txt"
(cd "$T"; printf '%s  %s\n' '92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7' small4.txt | sha256sum -c)
for kit in 355-one-h 355-no-h 455; do
  bash "$kit/replay.sh" "$T/profiles.txt" "$T/small4.txt"
done

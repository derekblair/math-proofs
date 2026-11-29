#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
here=$(pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
if (( $# == 1 )); then
  cp -- "$1" "$T/profiles.txt"
elif (( $# == 0 )); then
  base="$(realpath ../prescribed-cdc-robust-five)"
  term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
  "$CXX" -std=c++20 -O3 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -std=c++20 -O3 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo 'Expected zero arguments or exact five-mark catalogue' >&2
  exit 2
fi
head -1 DATA.sha256 | (cd "$T"; sha256sum -c)
for f in EDGE-BOTH-MONO-RICH-TARGET-AUDIT EDGE-MONO-RICH-BACK EDGE-H0-CLOSURE EDGE-H0-PAIR; do
  "$CXX" -std=c++20 -O3 "$f.cpp" -o "$T/$f"
done
for tuple in 'thin 2170 1539 THIN' 'vonly 7983 2483 V'; do
  read -r mode n k key <<< "$tuple"
  table="$T/EDGE-BOTH-MONO-RICH-TARGET-$key.txt"
  "$T/EDGE-BOTH-MONO-RICH-TARGET-AUDIT" "$T/profiles.txt" "$table" "$mode" 2>&1 |
    diff -u "EDGE-BOTH-MONO-RICH-TARGET-$key.log" -
  "$T/EDGE-BOTH-MONO-RICH-TARGET-AUDIT" "$T/profiles.txt" /dev/null "$mode" literal > "$T/literal" 2>/dev/null
  python3 EDGE-BOTH-MONO-TARGET-REPLAY.py "$T/literal" "$n" "$k" 2> "$T/audit.log" |
    diff -u <(sed 's/ *$//' "$table") -
  diff -u "EDGE-BOTH-MONO-RICH-AUDIT-$key.log" "$T/audit.log"
done
LC_ALL=C sort -u "$T/EDGE-BOTH-MONO-RICH-TARGET-THIN.txt" "$T/EDGE-BOTH-MONO-RICH-TARGET-V.txt"   > "$T/EDGE-BOTH-MONO-RICH-TARGETS.txt"
"$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$T/EDGE-BOTH-MONO-RICH-TARGETS.txt" "$T/back.ghosts" 2> "$T/back.log"
diff -u <(grep '^DONE' EDGE-BOTH-MONO-RICH-BACK.log) <(grep '^DONE' "$T/back.log")
test ! -s "$T/back.ghosts"
"$T/EDGE-H0-CLOSURE" "$T/profiles.txt" - "$T/EDGE-H0-FAMILY.txt" 2> "$T/h0.log"
diff -u <(grep '^DONE' EDGE-H0-CLOSURE.log) <(grep '^DONE' "$T/h0.log")
"$T/EDGE-H0-PAIR" "$T/EDGE-H0-FAMILY.txt" "$T/h0.ghosts" 2>&1 | diff -u EDGE-H0-PAIR.log -
test ! -s "$T/h0.ghosts"
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"${LEAN:-lean}" EdgeH0.lean | diff -u EDGE-H0-LEAN.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

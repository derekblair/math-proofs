#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
here=$(pwd)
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
 "$CXX" -std=c++20 -O3 "$base/fast.cpp" -o "$T/fast"
 "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
 "$CXX" -std=c++20 -O3 "$term/export.cpp" -o "$T/export"
 "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
 echo 'Expected zero arguments or joined five- and four-mark catalogues' >&2; exit 2
fi
head -2 DATA.sha256 | (cd "$T"; sha256sum -c)
python3 EDGE-SMALL-DATA.py "$T/four.txt" > "$T/small" 2>"$T/small.log"
grep -qx 'counts 3 58 9011' "$T/small.log"
for n in EDGE-E-F EDGE-BOTH-F-DIFF-X EDGE-MONO-RICH-BACK EDGE-ROLE-CONTROL; do
 "$CXX" -std=c++20 -O3 "$n.cpp" -o "$T/$n"
done
"$T/EDGE-ROLE-CONTROL" "$T/small" "$T/profiles.txt" > "$T/EDGE-ROLE-LITERAL.txt"
python3 EDGE-ROLE-LITERAL.py "$T/EDGE-ROLE-LITERAL.txt" | diff -u EDGE-ROLE-LITERAL.log -
for n in EDGE-E-F EDGE-BOTH-F-DIFF-X; do
 "$T/$n" "$T/small" "$T/profiles.txt" "$T/$n.thin" thin 2>&1 | diff -u "$n-THIN.log" -
 test ! -s "$T/$n.thin"
 "$T/$n" "$T/small" "$T/profiles.txt" "$T/$n-RICH.txt" rich 2>&1 | diff -u "$n-RICH.log" -
done
(cd "$T"; sha256sum -c "$here/DATA.sha256")
for n in EDGE-E-F EDGE-BOTH-F-DIFF-X; do
 "$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$T/$n-RICH.txt" "$T/$n.ghosts" 2> "$T/$n.final"
 diff -u <(grep '^DONE' "$n-RICH-BACK.log") <(grep '^DONE' "$T/$n.final")
 test ! -s "$T/$n.ghosts"
done
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

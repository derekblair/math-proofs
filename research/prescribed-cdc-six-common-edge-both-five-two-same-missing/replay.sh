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
for n in EDGE-BOTH-F-SAME-X EDGE-MONO-RICH-BACK; do
 "$CXX" -std=c++20 -O3 "$n.cpp" -o "$T/$n"
done
"$T/EDGE-BOTH-F-SAME-X" "$T/small" "$T/profiles.txt" "$T/thin" thin 2>&1 | diff -u EDGE-BOTH-F-SAME-X-THIN.log -
test ! -s "$T/thin"
r="$T/EDGE-BOTH-F-SAME-X-RICH.txt"
"$T/EDGE-BOTH-F-SAME-X" "$T/small" "$T/profiles.txt" "$r" rich 2>&1 | diff -u EDGE-BOTH-F-SAME-X-RICH.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$r" "$T/ghosts" 2> "$T/final"
diff -u <(grep '^DONE' EDGE-BOTH-F-SAME-X-RICH-BACK.log) <(grep '^DONE' "$T/final")
test ! -s "$T/ghosts"
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

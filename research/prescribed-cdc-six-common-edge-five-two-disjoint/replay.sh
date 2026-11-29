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
 echo 'Expected zero arguments or exact five- and four-mark catalogues' >&2; exit 2
fi
head -2 DATA.sha256 | (cd "$T"; sha256sum -c)
python3 EDGE-SMALL-DATA.py "$T/four.txt" > "$T/small" 2>"$T/small.log"
grep -qx 'counts 3 58 9011' "$T/small.log"
for n in EDGE-FIVE-TWO-DISJOINT-THIN EDGE-FIVE-TWO-DISJOINT-RICH-AUDIT EDGE-MONO-RICH-BACK; do
 "$CXX" -std=c++20 -O3 "$n.cpp" -o "$T/$n"
done
"$T/EDGE-FIVE-TWO-DISJOINT-THIN" "$T/small" "$T/profiles.txt" "$T/thin.ghosts" 2>&1 |
 diff -u EDGE-FIVE-TWO-DISJOINT-THIN.log -
test ! -s "$T/thin.ghosts"
"$T/EDGE-FIVE-TWO-DISJOINT-RICH-AUDIT" "$T/small" "$T/EDGE-FIVE-TWO-DISJOINT-RICH-TARGETS.txt" 2>&1 |
 diff -u EDGE-FIVE-TWO-DISJOINT-RICH-TARGETS.log -
"$T/EDGE-FIVE-TWO-DISJOINT-RICH-AUDIT" "$T/small" "$T/discard" audit  > "$T/EDGE-FIVE-TWO-RICH-LITERAL.txt" 2>/dev/null
python3 EDGE-FIVE-TWO-RICH-LITERAL.py "$T/EDGE-FIVE-TWO-RICH-LITERAL.txt" | diff -u EDGE-FIVE-TWO-RICH-LITERAL.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$T/EDGE-FIVE-TWO-DISJOINT-RICH-TARGETS.txt" "$T/rich.ghosts" 2>"$T/back.log"
diff -u <(grep '^DONE' EDGE-FIVE-TWO-DISJOINT-RICH-BACK.log) <(grep '^DONE' "$T/back.log")
test ! -s "$T/rich.ghosts"
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

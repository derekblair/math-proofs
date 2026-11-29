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
for n in EDGE-MONO-C-THIN EDGE-MONO-C-RICH-TARGET EDGE-RICH-BACK-MARK EDGE-MONO-C-RICH-REFINE EDGE-MONO-RICH-BACK; do
 "$CXX" -std=c++20 -O3 "$n.cpp" -o "$T/$n"
done
"$T/EDGE-MONO-C-THIN" "$T/small" "$T/profiles.txt" "$T/thin.ghosts" 2>&1 | diff -u EDGE-MONO-C-THIN.log -
test ! -s "$T/thin.ghosts"
lo="$T/EDGE-MONO-C-RICH-TARGET-LOW.txt"; keep="$T/EDGE-MONO-C-RICH-VIABLE-ROOTS.txt"; ex="$T/EDGE-MONO-C-RICH-EXACT-TARGET.txt"
"$T/EDGE-MONO-C-RICH-TARGET" "$T/small" "$lo" 1 2>&1 | diff -u EDGE-MONO-C-RICH-TARGET-LOW.log -
"$T/EDGE-RICH-BACK-MARK" "$T/profiles.txt" "$lo" "$T/relaxed.ghosts" "$keep" 2> "$T/lo.log"
diff -u <(grep -E '^(backtrace|DONE)' EDGE-MONO-C-RICH-MARK-BACK.log) <(grep -E '^(backtrace|DONE)' "$T/lo.log")
"$T/EDGE-MONO-C-RICH-REFINE" "$T/small" "$ex" "$keep" 2>&1 | diff -u EDGE-MONO-C-RICH-EXACT-TARGET.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$ex" "$T/exact.ghosts" 2>"$T/ex.log"
diff -u <(grep '^DONE' EDGE-MONO-C-RICH-EXACT-BACK.log) <(grep '^DONE' "$T/ex.log")
test ! -s "$T/exact.ghosts"
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

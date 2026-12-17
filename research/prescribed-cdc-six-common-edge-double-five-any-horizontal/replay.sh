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
 echo "Expected zero arguments or the exact joined five-mark catalogue" >&2; exit 2
fi
head -1 DATA.sha256 | (cd "$T"; sha256sum -c)
for n in ONE-H-DUAL-ANCHOR-GHOSTS ONE-H-FULL-INVERSE; do
 "$CXX" -std=c++20 -O3 "$n.cpp" -o "$T/$n"
done
r="$T/ONE-H-DUAL-ANCHOR-GHOST-ROOTS.txt"
g="$T/ONE-H-DUAL-ANCHOR-GHOSTS.txt"
f="$T/ONE-H-LITERAL-FIXTURES.txt"
e="$T/ONE-H-FULL-INVERSE-TARGETS.txt"
"$T/ONE-H-DUAL-ANCHOR-GHOSTS" "$T/profiles.txt" "$r" "$g" 2>"$T/project.log" | diff -u ONE-H-DUAL-ANCHOR-GHOSTS.log -
diff -u ONE-H-DUAL-ANCHOR-GHOSTS-DATA.log "$T/project.log"
"$T/ONE-H-FULL-INVERSE" "$T/profiles.txt" "$g" "$e" >"$f" 2>"$T/full.log"
diff -u ONE-H-FULL-INVERSE.log "$T/full.log"
test ! -s "$e"
(cd "$T"; sha256sum -c "$here/DATA.sha256")
python3 ONE-H-LITERAL-AUDIT.py "$f" | diff -u ONE-H-LITERAL-AUDIT.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
"${LEAN:-lean}" DualPromotion.lean | diff -u DualPromotion.log -
echo COMPLETE

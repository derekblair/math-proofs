#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
here=$(pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
if (( $# == 1 )); then
 cp -- "$1" "$T/four.txt"
elif (( $# == 0 )); then
 root="$(realpath ../prescribed-cdc-four-circuit)"
 cat "$root"/states-* > "$T/four.txt"
else
 echo 'Expected zero arguments or exact four-mark certificate' >&2; exit 2
fi
head -1 DATA.sha256 | (cd "$T"; sha256sum -c)
python3 EDGE-SMALL-DATA.py "$T/four.txt" > "$T/profiles" 2> "$T/profiles.log"
grep -qx 'counts 3 58 9011' "$T/profiles.log"
"$CXX" -std=c++20 -O3 CORE-2-THREE-AUDIT.cpp -o "$T/core"
"$T/core" "$T/profiles" /dev/null cohorts > "$T/CORE-2-THREE-COHORTS.txt" 2>/dev/null
python3 CORE-2-THREE-COHORTS.py "$T/profiles" 2> "$T/cohorts.log" | diff -u "$T/CORE-2-THREE-COHORTS.txt" -
diff -u CORE-2-THREE-COHORTS.log "$T/cohorts.log"
"$T/core" "$T/profiles" /dev/null literal > "$T/CORE-2-THREE-LITERAL.txt" 2>/dev/null
PYTHONDONTWRITEBYTECODE=1 python3 CORE-2-SIDE-LITERAL.py "$T/profiles" "$T/CORE-2-THREE-LITERAL.txt" | diff -u CORE-2-THREE-LITERAL.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$T/core" "$T/profiles" "$T/ghosts" 2>&1 | tee "$T/core.log" | diff -u CORE-2-THREE-SMALL.log -
test ! -s "$T/ghosts"
python3 CORE-2-THREE-GEOMETRY.py "$T/core.log" | diff -u CORE-2-THREE-GEOMETRY.log -
echo COMPLETE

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
"$CXX" -std=c++20 -O3 EDGE-OVERLAP-ONE-AUDIT.cpp -o "$T/edge"
"$T/edge" "$T/profiles" /dev/null literal > "$T/literal.txt" 2>/dev/null
python3 EDGE-OVERLAP-ONE-LITERAL.py "$T/profiles" 2> "$T/literal.log" | diff -u "$T/literal.txt" -
diff -u EDGE-OVERLAP-ONE-LITERAL.log "$T/literal.log"
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$T/edge" "$T/profiles" "$T/ghosts" 2>&1 | diff -u EDGE-OVERLAP-ONE.log -
test ! -s "$T/ghosts"
echo COMPLETE

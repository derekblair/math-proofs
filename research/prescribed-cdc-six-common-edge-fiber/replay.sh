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
"$CXX" -std=c++20 -O3 EDGE-FIBER-SPLIT-CERT.cpp -o "$T/fibre"
"$T/fibre" "$T/profiles" "$T/negative.txt" 2>&1 | diff -u EDGE-FIBER-SPLIT-CERT.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
python3 EDGE-FIBER-CERT-AUDIT.py "$T/negative.txt" | diff -u EDGE-FIBER-CERT-AUDIT.log -
"${LEAN:-lean}" FourFiber.lean | diff -u EDGE-FIBER-LEAN.log -
echo COMPLETE

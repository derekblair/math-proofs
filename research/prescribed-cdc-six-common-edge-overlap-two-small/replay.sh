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
"$CXX" -std=c++20 -O3 EDGE-OVERLAP-D-AUDIT.cpp -o "$T/edge"
"$T/edge" "$T/profiles" /dev/null fibre > "$T/EDGE-D-FIBRE-LITERAL.txt" 2> "$T/fib.log"
diff -u EDGE-D-FIBRE-LITERAL-CPP.log "$T/fib.log"
python3 EDGE-D-FIBRE-LITERAL.py "$T/EDGE-D-FIBRE-LITERAL.txt" | diff -u EDGE-D-FIBRE-LITERAL-PY.log -
python3 EDGE-OVERLAP2-FIBER-GATE.py "$T/profiles" | diff -u EDGE-OVERLAP2-FIBER-GATE.log -
(cd "$T"; sha256sum -c "$here/DATA.sha256")
for n in 0 1 2 3; do
  "$T/edge" "$T/profiles" "$T/ghosts" "$n" 2>&1 | tee "$T/r$n.log" | diff -u "EDGE-OVERLAP-D-ORDER-$n.log" -
  test ! -s "$T/ghosts"
done
python3 EDGE-D-GEOMETRY.py "$T"/r{0,1,2,3}.log | diff -u EDGE-D-GEOMETRY.log -
echo COMPLETE

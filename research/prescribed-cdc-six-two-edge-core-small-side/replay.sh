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
"$CXX" -std=c++20 -O3 CORE-2-SMALL-SIDE.cpp -o "$T/core"
for n in 1 2; do
  "$T/core" "$T/profiles" /dev/null "$n" literal > "$T/CORE-2-SIDE-LITERAL-$n.txt"
  PYTHONDONTWRITEBYTECODE=1 python3 CORE-2-SIDE-LITERAL.py "$T/profiles" "$T/CORE-2-SIDE-LITERAL-$n.txt" |
    diff -u "CORE-2-SIDE-LITERAL-$n.log" -
  if (( n == 1 )); then old=CORE-2-MONO-SMALL.log; else old=CORE-2-TWO-SMALL.log;fi
  "$T/core" "$T/profiles" "$T/ghosts" "$n" 2>&1 | diff -u "$old" -
  test ! -s "$T/ghosts"
done
(cd "$T"; sha256sum -c "$here/DATA.sha256")
echo COMPLETE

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
  base="$(realpath ../prescribed-cdc-four-circuit)"
  cat "$base"/states-* > "$T/four.txt"
else
  echo 'Expected zero arguments or exact joined four-mark certificate' >&2
  exit 2
fi
head -1 DATA.sha256 | (cd "$T"; sha256sum -c)
python3 EDGE-SMALL-DATA.py "$T/four.txt" > "$T/profiles" 2> "$T/data.log"
grep -qx 'counts 3 58 9011' "$T/data.log"
"$CXX" -std=c++20 -O3 EDGE-SMALL-AUDIT.cpp -o "$T/endpoint"
"$T/endpoint" "$T/profiles" /dev/null literal > "$T/literal.txt" 2> "$T/data-cpp.log"
python3 EDGE-SMALL-LITERAL.py "$T/profiles" 2> "$T/lit.log" | diff -u "$T/literal.txt" -
diff -u EDGE-SMALL-LITERAL.log "$T/lit.log"
tail -1 DATA.sha256 | (cd "$T"; sha256sum -c)
"$T/endpoint" "$T/profiles" "$T/ghosts" 2>&1 | diff -u EDGE-SMALL.log -
test ! -s "$T/ghosts"
echo COMPLETE

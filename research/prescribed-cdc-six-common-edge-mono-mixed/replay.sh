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
  echo 'Expected zero arguments or exact five-mark and four-mark catalogues' >&2
  exit 2
fi
(cd "$T"; sha256sum -c "$here/DATA.sha256")
python3 EDGE-SMALL-DATA.py "$T/four.txt" > "$T/small" 2>"$T/small.log"
grep -qx 'counts 3 58 9011' "$T/small.log"
for tag in EDGE-MONO-MIXED-AUDIT EDGE-MONO-RICH-TARGET EDGE-MONO-RICH-BACK; do
  "$CXX" -std=c++20 -O3 "$tag.cpp" -o "$T/$tag"
done
"$T/EDGE-MONO-MIXED-AUDIT" "$T/small" "$T/profiles.txt" "$T/thin.ghosts" 2>&1 | diff -u EDGE-MONO-MIXED.log -
test ! -s "$T/thin.ghosts"
"$T/EDGE-MONO-MIXED-AUDIT" "$T/small" "$T/profiles.txt" /dev/null literal > "$T/mixed.literal"
PYTHONDONTWRITEBYTECODE=1 python3 EDGE-MONO-MIXED-LITERAL.py "$T/mixed.literal" | diff -u EDGE-MONO-MIXED-LITERAL.log -
"$T/EDGE-MONO-RICH-TARGET" "$T/small" "$T/targets" 2>&1 | diff -u EDGE-MONO-RICH-TARGET.log -
"$T/EDGE-MONO-RICH-TARGET" "$T/small" /dev/null literal > "$T/opponents" 2> /dev/null
python3 EDGE-MONO-RICH-TARGET-AUDIT.py "$T/opponents" 2> "$T/opponents.log" | diff -u <(sed 's/ *$//' "$T/targets") -
diff -u EDGE-MONO-RICH-TARGET-AUDIT.log "$T/opponents.log"
"$T/EDGE-MONO-RICH-BACK" "$T/profiles.txt" "$T/targets" "$T/rich.ghosts" > "$T/back.log" 2>&1
diff -u <(grep '^DONE' EDGE-MONO-RICH-BACK.log) <(grep '^DONE' "$T/back.log")
test ! -s "$T/rich.ghosts"
"${LEAN:-lean}" EdgeMonoMixed.lean | diff -u EDGE-MONO-MIXED-LEAN.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo COMPLETE

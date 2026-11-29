#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
profiles="$(realpath "${1:?exact ordinary profile input required}")"
small4="$(realpath "${2:?exact four-mark input required}")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
for s in bkc355 audit355; do
  "$CXX" -O3 -std=c++20 "$s.cpp" -o "$T/$s"
done
python3 small3.py "$small4" --exact >"$T/small"
diff -u SMALL-EXACT.txt "$T/small"
"$T/audit355" "$profiles" "$T/small" >"$T/literal"
diff -u AUDIT-LITERAL.txt "$T/literal"
python3 audit355.py "$T/literal" | diff -u AUDIT-LITERAL.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
"$T/bkc355" "$profiles" "$T/small" "$T/ghosts" 2>&1 | diff -u ONEH.log -
test ! -s "$T/ghosts"
